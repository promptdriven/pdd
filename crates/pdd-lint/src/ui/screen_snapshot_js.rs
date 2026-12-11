// Prompt: prompts/cli/screen-compare.prompt.md

//! Self-contained browser DOM/SVG evaluator scripts for `pdd test --screen`
//! matching `promptdriven/pdd@0.1.54` (`src/core/ui/screen-snapshot.mjs` and
//! `src/core/ui/screen-compare.mjs`).

/// Inert SVG parser, CSP sandbox installer, and viewport extractor executed in
/// an initially blank browser document via CDP `Runtime.evaluate`.
pub(crate) const PREPARE_REFERENCE_JS: &str = r###"function prepareReference(source) {
  const doc = new DOMParser().parseFromString(source, 'image/svg+xml'), svg = doc.documentElement;
  if (doc.querySelector('parsererror') || svg.localName !== 'svg' || svg.namespaceURI !== 'http://www.w3.org/2000/svg') return { error: 'Malformed SVG drawing.' };
  if (doc.doctype || [...doc.childNodes].some(node => node.nodeType === 7)) return { error: 'Unsafe SVG document declarations.' };
  const safeDataImageRe = /^data:image\/(?:png|jpe?g|gif|webp|avif|bmp|x-icon|vnd\.microsoft\.icon);base64,[A-Za-z0-9+/=\s]+$/i;
  for (const element of doc.querySelectorAll('*')) {
    const tagLow = element.localName.toLowerCase();
    if (['script', 'foreignobject', 'iframe', 'object', 'embed', 'animate', 'animatemotion', 'animatetransform', 'set'].includes(tagLow)) return { error: `Unsafe or unsupported SVG element: ${element.localName}.` };
    for (const attr of element.attributes) {
      const attrLow = attr.localName.toLowerCase();
      if (/^on/i.test(attr.name)) return { error: 'Executable or external SVG resources are not allowed.' };
      if (attrLow === 'href' || attrLow === 'src') {
        const val = attr.value;
        const allowed = attrLow === 'href' && tagLow === 'image'
          ? safeDataImageRe.test(val.trim())
          : attrLow === 'href' && /^#[^\s]+$/.test(val);
        if (!allowed) return { error: 'Executable or external SVG resources are not allowed.' };
      }
    }
    const css = `${[...element.attributes].map(attr => attr.value).join(' ')} ${tagLow === 'style' ? element.textContent : ''}`;
    const withoutLocalUrls = css.replace(/url\(\s*(['"]?)#[^)'"\s]+\1\s*\)/gi, '');
    if (/\\|@import|@font-face|url\s*\(/i.test(withoutLocalUrls)) return { error: 'External or unsupported SVG CSS resources are not allowed.' };
  }
  let width, height;
  if (svg.hasAttribute('viewBox')) {
    const values = svg.getAttribute('viewBox').trim().split(/[\s,]+/).map(Number);
    if (values.length !== 4 || !values.every(Number.isFinite)) return { error: 'Invalid SVG viewBox.' };
    [, , width, height] = values;
  } else {
    const dimension = name => { const value = (svg.getAttribute(name) || '').trim(); return /^[+-]?(?:\d+(?:\.\d*)?|\.\d+)(?:e[+-]?\d+)?(?:px)?$/i.test(value) ? parseFloat(value) : NaN; };
    width = dimension('width'); height = dimension('height');
  }
  if (!(Number.isFinite(width) && Number.isFinite(height) && width > 0 && height > 0)) return { error: 'SVG needs a positive viewBox or numeric width/height viewport.' };
  document.head.innerHTML = '<meta http-equiv="Content-Security-Policy" content="default-src \'none\'; img-src data:; style-src \'unsafe-inline\'">';
  document.body.style.cssText = 'margin:0;padding:0;overflow:hidden';
  svg.setAttribute('width', width); svg.setAttribute('height', height);
  svg.style.width = `${width}px`; svg.style.height = `${height}px`; svg.style.display = 'block';
  document.body.append(document.importNode(svg, true));
  return { viewport: { width, height } };
}"###;

/// Browser DOM/SVG snapshot evaluator supporting app-local iframe/shadow
/// viewports, visibility/clip/effect checks, and optional `--look` inspection.
pub(crate) const SNAPSHOT_JS: &str = r###"function snapshot(reference, scope = globalThis.document, referenceViewport, selected, captureLook = false, fullPage = false) {
  const document = scope.ownerDocument || scope, win = document.defaultView;
  const getComputedStyle = element => win.getComputedStyle(element);
  const host = selected?.host, shadow = scope.nodeType === Node.DOCUMENT_FRAGMENT_NODE;
  const hostBox = shadow ? host.getBoundingClientRect() : null;
  const sx = shadow ? hostBox.width / host.offsetWidth : 1, sy = shadow ? hostBox.height / host.offsetHeight : 1;
  const left = shadow ? hostBox.left + host.clientLeft * sx : 0, top = shadow ? hostBox.top + host.clientTop * sy : 0;
  const docScrollHeight = !reference && fullPage && !selected
    ? Math.max(win.innerHeight || 0, document.documentElement?.scrollHeight || 0, document.body?.scrollHeight || 0)
    : 0;
  const width = selected?.width || win.innerWidth, height = selected?.height || (docScrollHeight > win.innerHeight ? docScrollHeight : win.innerHeight);
  const right = left + width * sx, bottom = top + height * sy;
  const normalize = text => text.replace(/\s+/g, ' ').trim();
  const elements = [...scope.querySelectorAll('*')], indexes = new Map(elements.map((el, i) => [el, i])), parts = [];
  const walker = document.createTreeWalker(scope.documentElement || scope, NodeFilter.SHOW_TEXT | NodeFilter.SHOW_CDATA_SECTION), textNodes = [], tokenIds = new Map();
  while (walker.nextNode()) { tokenIds.set(walker.currentNode, `text:${textNodes.length}`); textNodes.push(walker.currentNode); }
  const excluded = el => !!el.closest('title,desc,defs,metadata,script,style,noscript,template,symbol,marker,pattern,clipPath,mask,linearGradient,radialGradient,stop,filter');
  const svgPaint = new Set(['text', 'tspan', 'textPath', 'rect', 'circle', 'ellipse', 'path', 'polygon', 'polyline', 'line']);
  const svgContainer = new Set(['svg', 'g', 'a', 'switch']);
  const transparent = color => color === 'none' || color === 'transparent' || /^rgba\([^,]+,[^,]+,[^,]+,\s*0(?:\.0+)?\s*\)$/.test(color) || /\/\s*0(?:\.0+)?\s*\)$/.test(color);
  const emptyInset = value => {
    const match = /^inset\(([^)]+)\)(?:\s+(?:border|padding|content|margin)-box)?$/.exec(value);
    if (!match) return false;
    const [offsets, ...radii] = match[1].trim().split(/\s+round\s+/);
    if (radii.length > 1 || radii.length === 1 && !radii[0]) return false;
    const tokens = offsets.split(/\s+/);
    if (tokens.length < 1 || tokens.length > 4 || !tokens.every(token => /^(?:\d+(?:\.\d+)?|\.\d+)(?:%|px)$/.test(token))) return false;
    const pct = token => token.endsWith('%') ? Number(token.slice(0, -1)) : 0;
    const [t, r = t, b = t, l = r] = tokens.map(pct);
    return t + b >= 100 || l + r >= 100;
  };
  const emptyRect = value => {
    const match = /^rect\(([^,]+),\s*([^,]+),\s*([^,]+),\s*([^)]+)\)$/.exec(value);
    if (!match) return false;
    const coords = match.slice(1).map(part => {
      const token = part.trim();
      if (token === 'auto') return null;
      return /^[+-]?(?:\d+(?:\.\d+)?|\.\d+)px$/.test(token) ? Number(token.slice(0, -2)) : NaN;
    });
    if (coords.some(Number.isNaN)) return false;
    const [t, r, b, l] = coords;
    return t !== null && b !== null && b <= t || l !== null && r !== null && r <= l;
  };
  const collapsedClip = parent => {
    if (parent.namespaceURI !== 'http://www.w3.org/1999/xhtml' || parent.getRootNode() !== scope) return false;
    const effect = parent.ownerDocument.defaultView.getComputedStyle(parent);
    if (effect.maskImage !== 'none' || effect.filter !== 'none') return false;
    return emptyInset(effect.clipPath) || ['absolute', 'fixed'].includes(effect.position) && emptyRect(effect.clip) && (effect.clipPath === 'none' || emptyInset(effect.clipPath));
  };
  let unsupported;
  const painted = (color, opacity) => {
    if (transparent(color) || Number(opacity) === 0) return false;
    if (!color.startsWith('url(')) return true;
    const fragment = /^url\(["']?#([^"')]+)["']?\)$/.exec(color), paint = fragment && scope.getElementById(fragment[1]);
    if (paint && ['linearGradient', 'radialGradient'].includes(paint.localName)) {
      if (paint.hasAttribute('href') || paint.hasAttribute('xlink:href')) { unsupported = 'Unsupported SVG paint inheritance; visible paint cannot be established.'; return false; }
      return [...paint.querySelectorAll('stop')].some(stop => { const style = getComputedStyle(stop); return !transparent(style.stopColor) && Number(style.stopOpacity) > 0; });
    }
    unsupported = 'Unsupported SVG paint resource; visible paint cannot be established.';
    return false;
  };
  const textPaint = style => {
    if (style.webkitTextSecurity && style.webkitTextSecurity !== 'none' || parseFloat(style.webkitTextStrokeWidth) > 0 || style.textShadow !== 'none') {
      unsupported = 'Unsupported text masking, stroke or shadow; literal visible text cannot be established.';
      return false;
    }
    return !transparent(style.webkitTextFillColor || style.color);
  };
  const controlValue = el => {
    if (el.localName === 'textarea') return el.value;
    if (el.localName === 'select') return el.selectedOptions[0]?.label || '';
    if (el.localName !== 'input') return '';
    if (['date', 'month', 'week', 'time', 'datetime-local'].includes(el.type)) {
      if (visible(el, el.getBoundingClientRect(), 'surface')) unsupported = 'Unsupported native control formatting; literal visible text cannot be established.';
      return '';
    }
    return ['text', 'search', 'tel', 'url', 'email', 'number', 'button', 'submit', 'reset'].includes(el.type) ? el.value : '';
  };
  const htmlPaint = el => {
    const style = getComputedStyle(el);
    return !transparent(style.backgroundColor) || ['Top', 'Right', 'Bottom', 'Left'].some(side => !['none', 'hidden'].includes(style[`border${side}Style`]) && parseFloat(style[`border${side}Width`]) > 0 && !transparent(style[`border${side}Color`]))
      || !['none', 'hidden'].includes(style.outlineStyle) && parseFloat(style.outlineWidth) > 0 && !transparent(style.outlineColor)
      || ['input', 'textarea', 'select'].includes(el.localName) && (style.appearance !== 'none' || !!controlValue(el) && textPaint(style));
  };
  const hasVisibleStroke = style => {
    if (!(parseFloat(style.strokeWidth) > 0)) return false;
    const saved = unsupported;
    const ok = painted(style.stroke, style.strokeOpacity);
    unsupported = saved;
    return ok;
  };
  const expandAxisAlignedLineBox = (el, box, style) => {
    if (!(el.namespaceURI === 'http://www.w3.org/2000/svg' && el.localName === 'line' && !(box.width > 0 && box.height > 0))) return null;
    const strokeW = parseFloat(style.strokeWidth);
    if (!(strokeW > 0) || !hasVisibleStroke(style)) return null;
    const matrix = el.getScreenCTM?.();
    const halfStroke = strokeW / 2;
    const sxLine = matrix ? Math.hypot(matrix.a, matrix.c) : 1;
    const syLine = matrix ? Math.hypot(matrix.b, matrix.d) : 1;
    const expandX = box.width > 0 ? 0 : halfStroke * (sxLine || 1);
    const expandY = box.height > 0 ? 0 : halfStroke * (syLine || 1);
    const expanded = {
      left: box.left - expandX,
      right: box.right + expandX,
      top: box.top - expandY,
      bottom: box.bottom + expandY,
      x: box.left - expandX,
      y: box.top - expandY,
      width: box.width + 2 * expandX,
      height: box.height + 2 * expandY,
    };
    return expanded.width > 0 && expanded.height > 0 ? expanded : null;
  };
  const expandSvgContainerBox = (el, box) => {
    if (!(el.namespaceURI === 'http://www.w3.org/2000/svg' && svgContainer.has(el.localName) && !(box.width > 0 && box.height > 0))) return null;
    let l = Infinity, t = Infinity, r = -Infinity, b = -Infinity;
    for (const child of el.querySelectorAll('*')) {
      if (excluded(child)) continue;
      const cBox = child.getBoundingClientRect();
      const cEff = expandAxisAlignedLineBox(child, cBox, getComputedStyle(child)) || (cBox.width > 0 && cBox.height > 0 ? cBox : null);
      if (!cEff) continue;
      l = Math.min(l, cEff.left); t = Math.min(t, cEff.top); r = Math.max(r, cEff.right); b = Math.max(b, cEff.bottom);
    }
    return r > l && b > t ? { left: l, top: t, right: r, bottom: b, x: l, y: t, width: r - l, height: b - t } : null;
  };
  const effectiveBox = (el, box, style) => expandAxisAlignedLineBox(el, box, style) || expandSvgContainerBox(el, box);
  const visible = (el, box, kind) => {
    const effects = [];
    if (selected && !shadow) for (let outer = host; outer; outer = outer.parentElement) {
      const style = outer.ownerDocument.defaultView.getComputedStyle(outer);
      if (style.display === 'none' || ['hidden', 'collapse'].includes(style.visibility) || Number(style.opacity) === 0 || style.contentVisibility === 'hidden') return false;
      if (style.clipPath !== 'none' || !['auto', 'rect(auto, auto, auto, auto)'].includes(style.clip) || style.maskImage !== 'none' || style.filter !== 'none') effects.push(outer);
    }
    const style = getComputedStyle(el), svg = el.namespaceURI === 'http://www.w3.org/2000/svg';
    const expandedBox = effectiveBox(el, box, style);
    const effBox = expandedBox || box;
    const degenerate = !expandedBox && svg && svgPaint.has(el.localName) && !(effBox.width > 0 && effBox.height > 0);
    const matrix = degenerate && el.getScreenCTM?.();
    const stroke = degenerate ? parseFloat(style.strokeWidth) * Math.max(1, parseFloat(style.strokeMiterlimit) || 1) : 0;
    const margin = matrix ? stroke * Math.max(1, Math.abs(matrix.a) + Math.abs(matrix.c), Math.abs(matrix.b) + Math.abs(matrix.d)) : stroke;
    const probe = degenerate ? { left: effBox.left - margin, right: effBox.right + margin, top: effBox.top - margin, bottom: effBox.bottom + margin, width: effBox.width + 2 * margin, height: effBox.height + 2 * margin } : effBox;
    if (!(probe.width > 0 && probe.height > 0 && probe.right > left && probe.bottom > top && probe.left < right && probe.top < bottom)) return false;
    const intersection = { left: Math.max(left, probe.left), top: Math.max(top, probe.top), right: Math.min(right, probe.right), bottom: Math.min(bottom, probe.bottom) };
    for (let parent = el; parent; parent = parent.parentElement || (shadow && parent.getRootNode() === scope ? host : null)) {
      const style = getComputedStyle(parent);
      if (style.display === 'none' || ['hidden', 'collapse'].includes(style.visibility) || Number(style.opacity) === 0 || style.contentVisibility === 'hidden') return false;
      if (style.clipPath !== 'none' || !['auto', 'rect(auto, auto, auto, auto)'].includes(style.clip) || style.maskImage !== 'none' || style.filter !== 'none') effects.push(parent);
      if (parent !== el && (!shadow || parent === host || scope.contains(parent)) && /(hidden|clip|scroll|auto)/.test(`${style.overflowX} ${style.overflowY}`)) {
        const clip = parent.getBoundingClientRect();
        const scaleX = clip.width / (parent.offsetWidth || parent.clientWidth || clip.width), scaleY = clip.height / (parent.offsetHeight || parent.clientHeight || clip.height);
        if (/(hidden|clip|scroll|auto)/.test(style.overflowX)) { intersection.left = Math.max(intersection.left, clip.left + parent.clientLeft * scaleX); intersection.right = Math.min(intersection.right, clip.left + (parent.clientLeft + parent.clientWidth) * scaleX); }
        if (/(hidden|clip|scroll|auto)/.test(style.overflowY)) { intersection.top = Math.max(intersection.top, clip.top + parent.clientTop * scaleY); intersection.bottom = Math.min(intersection.bottom, clip.top + (parent.clientTop + parent.clientHeight) * scaleY); }
        if (intersection.right <= intersection.left || intersection.bottom <= intersection.top) return false;
      }
    }
    if (degenerate && !(parseFloat(style.strokeWidth) > 0 && painted(style.stroke, style.strokeOpacity))) return false;
    if (effects.length) {
      if (!reference && effects.every(collapsedClip)) return false;
      unsupported = 'Unsupported applied clip-path, clip, mask or filter; visible parts cannot be established.';
      return false;
    }
    if ((kind === 'text' || ['text', 'tspan', 'textPath'].includes(el.localName)) && !textPaint(style)) return false;
    if (svg) {
      if (svgPaint.has(el.localName)) {
        const strokePaint = parseFloat(style.strokeWidth) > 0 && painted(style.stroke, style.strokeOpacity);
        if (degenerate) {
          if (strokePaint) unsupported = `Unsupported SVG stroke geometry for ${el.localName}; visible bounds cannot be established.`;
          return false;
        }
        if (!(el.localName !== 'line' && painted(style.fill, style.fillOpacity)) && !strokePaint) return false;
      } else if (svgContainer.has(el.localName)) {
        return [...el.querySelectorAll('*')].some(child => !excluded(child) && visible(child, child.getBoundingClientRect(), child.localName === 'text' ? 'text' : 'id'));
      } else if (el.localName === 'image') {
        return true;
      } else if (el.localName === 'use') {
        const ref = (el.getAttribute('href') || el.getAttributeNS('http://www.w3.org/1999/xlink', 'href') || '').trim();
        return ref.startsWith('#') && ref.length > 1 && !!scope.getElementById(ref.slice(1));
      } else {
        if (painted(style.fill, style.fillOpacity) || parseFloat(style.strokeWidth) > 0 && painted(style.stroke, style.strokeOpacity)) unsupported = `Unsupported SVG element: ${el.localName}; visible paint cannot be established.`;
        return false;
      }
    } else if (kind === 'id') {
      if (htmlPaint(el)) return true;
      const intersects = child => child.right > box.left && child.left < box.right && child.bottom > box.top && child.top < box.bottom;
      for (const node of textNodes) {
        if (!el.contains(node) || !normalize(node.textContent) || excluded(node.parentElement)) continue;
        const range = document.createRange(); range.selectNodeContents(node); const bounds = range.getBoundingClientRect();
        if (intersects(bounds) && visible(node.parentElement, bounds, 'text')) return true;
      }
      for (const child of el.querySelectorAll('*')) {
        if (excluded(child)) continue;
        const bounds = child.getBoundingClientRect();
        if (intersects(bounds) && (child.namespaceURI === 'http://www.w3.org/2000/svg' ? visible(child, bounds, 'id') : htmlPaint(child) && visible(child, bounds, 'surface'))) return true;
      }
      if (style.backgroundImage !== 'none' || style.boxShadow !== 'none' || ['img', 'canvas', 'video'].includes(el.localName)) unsupported = 'Unsupported HTML image or shadow paint; visible parts cannot be established.';
      return false;
    }
    return true;
  };
  const item = (el, kind, value, bounds) => {
    const rawBox = bounds || el.getBoundingClientRect();
    const box = effectiveBox(el, rawBox, getComputedStyle(el)) || rawBox;
    const ancestors = [];
    for (let parent = el.parentElement; parent; parent = parent.parentElement) ancestors.push(indexes.get(parent));
    const region = el.parentElement?.closest('[id]')?.id || null;
    return { kind, value, node: indexes.get(el), ancestors, region, visible: visible(el, rawBox, kind), box: referenceViewport ? {
        x: (box.x - left) / sx * referenceViewport.width / width,
        y: (box.y - top) / sy * referenceViewport.height / height,
        width: box.width / sx * referenceViewport.width / width,
        height: box.height / sy * referenceViewport.height / height,
      } : { x: box.x, y: box.y, width: box.width, height: box.height },
      tokens: textNodes.filter(node => el.contains(node) && normalize(node.textContent)).map(node => tokenIds.get(node)) };
  };
  const textInfo = new Map(textNodes.map(node => {
    const el = node.parentElement, range = document.createRange(); range.selectNodeContents(node);
    return [node, { value: normalize(node.textContent), box: range.getBoundingClientRect(), visible: !!el && !excluded(el) && !el.closest('textarea,select,option') && !(reference && el.closest('[data-context-only="true"],.context-only')) && visible(el, range.getBoundingClientRect(), 'text') }];
  }));
  const renderedText = node => {
    if (node.nodeType === Node.TEXT_NODE || node.nodeType === Node.CDATA_SECTION_NODE) return textInfo.get(node)?.visible ? node.textContent : '';
    if (node.nodeType !== Node.ELEMENT_NODE || excluded(node) || ['textarea', 'select', 'option'].includes(node.localName)) return '';
    if (node.localName === 'br') return '\n';
    const text = [...node.childNodes].map(renderedText).join('');
    return node.namespaceURI !== 'http://www.w3.org/2000/svg' && /^(block|flex|grid|table|list-item)/.test(getComputedStyle(node).display) ? `\n${text}\n` : text;
  };
  const referenceIds = new Set();
  for (const el of elements) {
    const metadata = excluded(el);
    if (reference && (metadata || el.closest('[data-context-only="true"],.context-only'))) continue;
    if (!metadata && el.namespaceURI === 'http://www.w3.org/2000/svg' && !svgContainer.has(el.localName)) visible(el, el.getBoundingClientRect(), 'id');
    if (el.id) {
      const part = metadata ? { kind: 'id', value: el.id, node: indexes.get(el), visible: false, box: { x: 0, y: 0, width: 0, height: 0 }, ancestors: [], region: null } : item(el, 'id', el.id);
      if (!reference || part.visible) {
        if (reference && referenceIds.has(el.id)) return { error: `Duplicate reference id: ${el.id}.` };
        referenceIds.add(el.id); parts.push(part);
      }
    }
    if (metadata) continue;
    if (reference && el.localName !== 'text') continue;
    const content = textNodes.filter(node => el.contains(node) && textInfo.get(node).value);
    const rendered = content.filter(node => textInfo.get(node).visible);
    const control = ['input', 'textarea', 'select'].includes(el.localName);
    const value = normalize(control ? controlValue(el) : renderedText(el));
    if (!value) continue;
    const boxes = rendered.map(node => textInfo.get(node).box);
    const bounds = boxes.length ? { left: Math.min(...boxes.map(box => box.left)), top: Math.min(...boxes.map(box => box.top)), right: Math.max(...boxes.map(box => box.right)), bottom: Math.max(...boxes.map(box => box.bottom)) } : null;
    if (bounds) Object.assign(bounds, { x: bounds.left, y: bounds.top, width: bounds.right - bounds.left, height: bounds.bottom - bounds.top });
    const part = item(el, 'text', value, control ? undefined : bounds);
    if (control) part.tokens = [`control:${part.node}`];
    else part.tokens = rendered.map(node => tokenIds.get(node));
    if (!reference || part.visible) parts.push(part);
  }
  if (!reference) for (const node of textNodes) {
    const el = node.parentElement, value = normalize(node.textContent);
    if (!value || !el || excluded(el) || el.closest('textarea,select,option')) continue;
    const part = item(el, 'text', value, textInfo.get(node).box);
    part.ancestors = [part.node, ...part.ancestors]; part.node = tokenIds.get(node); part.tokens = [part.node]; part.region = el.closest('[id]')?.id || null;
    parts.push(part);
  }
  if (unsupported) return { error: unsupported };
  const filteredParts = parts.filter(part => reference || part.kind !== 'text' || !parts.some(other => other !== part && other.kind === 'text' && other.value === part.value && (!part.visible || other.visible) && other.ancestors.includes(part.node)));
  if (!captureLook) return { parts: filteredParts };
  const probeVisible = (el, box, kind) => {
    const saved = unsupported;
    const ok = visible(el, box, kind);
    unsupported = saved;
    return ok;
  };
  const scaleBox = box => referenceViewport ? {
    x: (box.x - left) / sx * referenceViewport.width / width,
    y: (box.y - top) / sy * referenceViewport.height / height,
    width: box.width / sx * referenceViewport.width / width,
    height: box.height / sy * referenceViewport.height / height,
  } : { x: box.x, y: box.y, width: box.width, height: box.height };
  const parseRgb = (color, opacity = 1) => {
    if (!color || transparent(color) || !(Number(opacity) > 0)) return null;
    if (color.startsWith('url(')) {
      const fragment = /^url\(["']?#([^"')]+)["']?\)$/.exec(color), paint = fragment && scope.getElementById(fragment[1]);
      if (paint && ['linearGradient', 'radialGradient'].includes(paint.localName)) {
        for (const stop of paint.querySelectorAll('stop')) {
          const st = getComputedStyle(stop), rgb = parseRgb(st.stopColor, st.stopOpacity);
          if (rgb) return rgb;
        }
      }
      return null;
    }
    const match = /^rgba?\(\s*([\d.]+)[\s,]+([\d.]+)[\s,]+([\d.]+)(?:[\s,/]+([\d.]+))?\s*\)$/i.exec(color);
    if (!match) return null;
    const alpha = (match[4] === undefined ? 1 : Number(match[4])) * Number(opacity);
    return alpha > 0 ? [Math.round(Number(match[1])), Math.round(Number(match[2])), Math.round(Number(match[3]))] : null;
  };
  const rgbDist = (a, b) => Math.hypot(a[0] - b[0], a[1] - b[1], a[2] - b[2]);
  const vw = referenceViewport ? referenceViewport.width : width, vh = referenceViewport ? referenceViewport.height : height;
  const shapeTag = el => svgPaint.has(el.localName) && !['text', 'tspan', 'textPath', 'line'].includes(el.localName);
  let canvasColor = null;
  const lookBoxes = [];
  if (reference) {
    const rootSvg = scope.querySelector('svg');
    if (rootSvg) {
      const rootStyle = getComputedStyle(rootSvg);
      canvasColor = parseRgb(rootStyle.backgroundColor, rootStyle.opacity);
    }
    for (const el of elements) {
      if (excluded(el) || el.closest('[data-context-only="true"],.context-only') || !shapeTag(el)) continue;
      const raw = el.getBoundingClientRect();
      if (!probeVisible(el, raw, 'id')) continue;
      const b = scaleBox(raw);
      if (b.width >= 0.85 * vw && b.height >= 0.85 * vh) {
        const st = getComputedStyle(el), fill = parseRgb(st.fill, st.fillOpacity);
        if (fill) { canvasColor = fill; break; }
      }
    }
    for (const part of parts) {
      if (part.kind !== 'id' || !part.visible) continue;
      const el = elements[part.node], b = part.box;
      if (!el || b.width < 24 || b.height < 16 || (b.width >= 0.85 * vw && b.height >= 0.85 * vh)) continue;
      const shape = shapeTag(el) ? el : svgContainer.has(el.localName) ? [...el.querySelectorAll('*')].find(child => !excluded(child) && !child.closest('[data-context-only="true"],.context-only') && shapeTag(child) && probeVisible(child, child.getBoundingClientRect(), 'id') && scaleBox(child.getBoundingClientRect()).width >= 0.7 * b.width && scaleBox(child.getBoundingClientRect()).height >= 0.7 * b.height) : null;
      if (!shape) continue;
      const st = getComputedStyle(shape), fill = parseRgb(st.fill, st.fillOpacity), stroke = parseFloat(st.strokeWidth) > 0 ? parseRgb(st.stroke, st.strokeOpacity) : null;
      if ((fill && (!canvasColor || rgbDist(fill, canvasColor) > 12)) || stroke !== null) lookBoxes.push({ id: part.value, box: b, fill, stroke });
    }
  } else {
    let bg = null;
    for (const rootEl of shadow ? [host] : [scope.documentElement, scope.body].filter(Boolean)) {
      const st = getComputedStyle(rootEl), c = parseRgb(st.backgroundColor, st.opacity);
      if (c) bg = c;
    }
    const container = shadow ? scope : (scope.body || scope.documentElement);
    const topChildren = container ? [...container.children].filter(child => !excluded(child) && probeVisible(child, child.getBoundingClientRect(), 'surface')) : [];
    if (topChildren.length === 1) {
      const mainEl = topChildren[0], mb = scaleBox(mainEl.getBoundingClientRect()), mst = getComputedStyle(mainEl);
      if (mainEl.namespaceURI === 'http://www.w3.org/2000/svg' && mb.width >= 0.85 * vw && mb.height >= 0.85 * vh) {
        const mc = parseRgb(mst.backgroundColor, mst.opacity);
        if (mc) bg = mc;
        const backdrop = [...mainEl.querySelectorAll('*')].find(child => !excluded(child) && shapeTag(child) && probeVisible(child, child.getBoundingClientRect(), 'id') && scaleBox(child.getBoundingClientRect()).width >= 0.85 * vw && scaleBox(child.getBoundingClientRect()).height >= 0.85 * vh);
        if (backdrop) {
          const bst = getComputedStyle(backdrop), bf = parseRgb(bst.fill, bst.fillOpacity);
          if (bf) bg = bf;
        }
      } else if (mb.width >= 0.85 * vw && mb.height >= 0.85 * vh) {
        const mc = parseRgb(mst.backgroundColor, mst.opacity);
        if (mc) bg = mc;
      }
    }
    canvasColor = bg || [255, 255, 255];
    const surfacePaint = target => {
      if (target.namespaceURI === 'http://www.w3.org/2000/svg') {
        const tb = scaleBox(target.getBoundingClientRect());
        const shape = shapeTag(target) ? target : svgContainer.has(target.localName) ? [...target.querySelectorAll('*')].find(child => !excluded(child) && shapeTag(child) && probeVisible(child, child.getBoundingClientRect(), 'id') && scaleBox(child.getBoundingClientRect()).width >= 0.7 * tb.width && scaleBox(child.getBoundingClientRect()).height >= 0.7 * tb.height) : null;
        if (!shape) return { fill: null, stroke: null, painted: false };
        const st = getComputedStyle(shape), fill = parseRgb(st.fill, st.fillOpacity), stroke = parseFloat(st.strokeWidth) > 0 ? parseRgb(st.stroke, st.strokeOpacity) : null;
        return { fill, stroke, painted: Boolean((fill && rgbDist(fill, canvasColor) > 12) || stroke !== null) };
      }
      const st = getComputedStyle(target), fill = parseRgb(st.backgroundColor, st.opacity);
      let stroke = null;
      for (const side of ['Top', 'Right', 'Bottom', 'Left']) {
        if (!['none', 'hidden'].includes(st[`border${side}Style`]) && parseFloat(st[`border${side}Width`]) > 0) {
          const bc = parseRgb(st[`border${side}Color`], st.opacity);
          if (bc) { stroke = bc; break; }
        }
      }
      if (!stroke && !['none', 'hidden'].includes(st.outlineStyle) && parseFloat(st.outlineWidth) > 0) stroke = parseRgb(st.outlineColor, st.opacity);
      return { fill, stroke, painted: Boolean((fill && rgbDist(fill, canvasColor) > 12) || stroke !== null) };
    };
    const isActiveElement = target => {
      if (!target || typeof target.getAttribute !== 'function') return false;
      const ariaCurrent = (target.getAttribute('aria-current') || '').trim().toLowerCase();
      if (ariaCurrent && ariaCurrent !== 'false') return true;
      for (const attr of ['aria-selected', 'aria-pressed', 'aria-checked', 'data-active', 'data-selected']) {
        if ((target.getAttribute(attr) || '').trim().toLowerCase() === 'true') return true;
      }
      const dataState = (target.getAttribute('data-state') || '').trim().toLowerCase();
      if (['active', 'selected', 'current', 'checked', 'pressed', 'on'].includes(dataState)) return true;
      if (target.classList && [...target.classList].some(cls => /^(?:is-)?(?:active|selected|current)$/i.test(cls))) return true;
      try { if (typeof target.matches === 'function' && target.matches(':active, :checked')) return true; } catch {}
      return false;
    };
    for (const part of parts) {
      if (part.kind !== 'id') continue;
      const el = elements[part.node];
      if (!el || !part.visible) {
        lookBoxes.push({ id: part.value, visible: Boolean(part.visible), painted: false, box: part.box, fill: null, stroke: null });
        continue;
      }
      let own = surfacePaint(el);
      let activeState = isActiveElement(el);
      if (!own.painted && own.fill === null && own.stroke === null) {
        const visChildren = [...el.children].filter(child => !excluded(child) && probeVisible(child, child.getBoundingClientRect(), 'surface'));
        if (visChildren.length === 1) {
          const cb = scaleBox(visChildren[0].getBoundingClientRect());
          if (cb.width >= 0.8 * part.box.width && cb.height >= 0.8 * part.box.height) {
            own = surfacePaint(visChildren[0]);
            activeState = activeState || isActiveElement(visChildren[0]);
          }
        }
      }
      lookBoxes.push({
        id: part.value,
        visible: true,
        painted: own.painted,
        box: part.box,
        fill: own.fill,
        stroke: own.stroke,
        ...(activeState ? { activeState: true } : {}),
      });
    }
  }
  return {
    parts: filteredParts,
    look: { canvasColor, boxes: lookBoxes },
  };
}"###;

/// Prompt Interpreter Screen door readiness evaluator executed in the loaded page.
/// Read-only: never clicks controls or dispatches action requests.
pub(crate) const CAPTURE_PAGE_JS: &str = r###"async function capturePage(snapshotFn, referenceViewport, captureLook = false, fullPage = false) {
  const root = document.documentElement, version = root.getAttribute('data-pdd-screen-door');
  const legacy = root.hasAttribute('data-try-session') && [...document.querySelectorAll('base[href]')].some(base => {
    try { return new URL(base.href).pathname === '/__pdd/screen/'; } catch { return false; }
  }) && [...document.scripts].some(script => {
    try { const url = new URL(script.src); return url.origin === location.origin && url.pathname === '/__pdd/screen/door-screen.js'; } catch { return false; }
  });
  const notReady = (state, reason) => ({ notReady: { state, reason } });
  if (version === null && !legacy) {
    await new Promise((resolve, reject) => {
      const deadline = setTimeout(() => reject(Error('Page load timed out')), 15000);
      const ready = async () => { try { await document.fonts.ready; await new Promise(r => requestAnimationFrame(() => requestAnimationFrame(r))); clearTimeout(deadline); resolve(); } catch (error) { clearTimeout(deadline); reject(error); } };
      if (document.readyState === 'complete') ready(); else addEventListener('load', ready, { once: true });
    });
    return snapshotFn(false, undefined, undefined, undefined, captureLook, fullPage);
  }
  const started = performance.now(), expired = () => performance.now() - started >= 10000;
  const observe = () => {
    if (root.getAttribute('data-pdd-screen-door') !== '1') return { state: 'unknown', reason: 'viewer-update-required' };
    const state = root.getAttribute('data-pdd-screen-state');
    if (!['loading', 'ready', 'not-open', 'error'].includes(state)) return { state: 'unknown', reason: 'viewer-update-required' };
    if (state === 'not-open') return { state, reason: 'not-open' };
    if (state === 'error') {
      const reason = root.getAttribute('data-pdd-screen-reason');
      return ['state-read-failed', 'render-failed', 'action-unknown'].includes(reason) ? { state, reason } : { state: 'unknown', reason: 'viewer-update-required' };
    }
    return { state };
  };
  const surface = () => {
    const frames = document.querySelectorAll('#frame');
    if (frames.length !== 1) return null;
    const marked = frames[0].querySelectorAll('[data-pdd-app-frame]');
    if (marked.length !== 1 || !marked[0].isConnected) return null;
    const host = marked[0], kind = host.getAttribute('data-pdd-app-frame');
    if (kind === 'html' && host.localName === 'iframe') {
      try {
        const doc = host.contentDocument, win = host.contentWindow;
        if (!doc?.documentElement || !win || !(win.innerWidth > 0 && win.innerHeight > 0)) return null;
        return { host, scope: doc, win, width: win.innerWidth, height: win.innerHeight };
      } catch { return null; }
    }
    if (kind === 'shadow' && host.shadowRoot && host.clientWidth > 0 && host.clientHeight > 0 && host.getBoundingClientRect().width > 0 && host.getBoundingClientRect().height > 0) return { host, scope: host.shadowRoot, win: window, width: host.clientWidth, height: host.clientHeight };
    return null;
  };
  let selected, settled = false, settleError, lastState = 'loading';
  for (;;) {
    const observation = observe();
    if (observation.reason) return notReady(observation.state, observation.reason);
    lastState = observation.state;
    if (expired()) return notReady(lastState, 'timeout');
    if (lastState === 'ready') {
      const current = surface();
      if (!current) return notReady('ready', 'surface-unavailable');
      if (current.host !== selected?.host || current.scope !== selected?.scope) {
        selected = current; settled = false; settleError = undefined;
        const identity = selected;
        (async () => {
          if (current.scope.nodeType === Node.DOCUMENT_NODE && current.scope.readyState !== 'complete') await new Promise(resolve => current.host.addEventListener('load', resolve, { once: true }));
          await (current.scope.ownerDocument || current.scope).fonts.ready;
          await new Promise(resolve => current.win.requestAnimationFrame(() => current.win.requestAnimationFrame(resolve)));
          if (selected === identity) settled = true;
        })().catch(error => { if (selected === identity) settleError = error; });
      }
      if (settleError) throw settleError;
      if (settled) {
        const result = snapshotFn(false, current.scope, referenceViewport, current, captureLook);
        const after = observe(), latest = surface();
        if (after.reason) return notReady(after.state, after.reason);
        if (expired()) return notReady(after.state, 'timeout');
        if (after.state === 'ready' && latest?.host === current.host && latest?.scope === current.scope) return result;
        selected = undefined; settled = false;
      }
    } else { selected = undefined; settled = false; }
    await new Promise(resolve => setTimeout(resolve, Math.min(25, Math.max(1, 10000 - (performance.now() - started)))));
  }
}"###;

pub(crate) fn build_prepare_reference_expr(svg_source: &str) -> String {
    let encoded = serde_json::to_string(svg_source).unwrap_or_else(|_| "\"\"".to_string());
    format!("({PREPARE_REFERENCE_JS})({encoded})")
}

pub(crate) fn build_reference_snapshot_expr(look: bool) -> String {
    let look_lit = if look { "true" } else { "false" };
    format!("({SNAPSHOT_JS})(true, undefined, undefined, undefined, {look_lit})")
}

pub(crate) fn build_capture_page_expr(
    width: f64,
    height: f64,
    look: bool,
    full_page: bool,
) -> String {
    let vp_json = serde_json::json!({ "width": width, "height": height }).to_string();
    let look_lit = if look { "true" } else { "false" };
    let fp_lit = if full_page { "true" } else { "false" };
    format!("({CAPTURE_PAGE_JS})({SNAPSHOT_JS}, {vp_json}, {look_lit}, {fp_lit})")
}
