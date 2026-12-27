used = False


def redeem():
    global used
    if used:
        return 0
    used = True
    return 3
