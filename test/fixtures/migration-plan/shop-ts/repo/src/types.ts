export interface Line {
  sku: string;
  qty: number;
  price: number;
}

export interface Cart {
  lines: Line[];
}
