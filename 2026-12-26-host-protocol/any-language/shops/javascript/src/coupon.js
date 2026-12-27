let used = false;
export function redeem() {
  if (used) return 0;
  used = true;
  return 3;
}
