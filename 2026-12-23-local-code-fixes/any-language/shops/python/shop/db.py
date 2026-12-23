def query(sql, params):
    raise RuntimeError(f"no database configured for {sql} {len(params)}")
