"""Compose cost/semantic cells on a shared integer input, before maximizing."""
from budget import Region
from symbolic_bytecode import Cell


def compose(legs):
    """Each ordered leg: (verified total rows, quotient shift, parity flip).

    Transfer sends 2*k+r to 2*(k+shift)+(r xor flip).
    Requires additive costs and identical ordered wrapper behavior/costs.
    """
    result = (Region(Cell(0),(0,0,0)), Region(Cell(1),(0,0,0)))
    if not legs:
        raise ValueError('empty continuation')
    for rows,shift,flip in legs:
        if type(shift) is not int or type(flip) is not int or flip not in (0,1) or not rows:
            raise ValueError('unsupported or missing argument transfer')
        out = []
        for a in result:
            for b in rows:
                c,d=a.cell,b.cell
                if c.parity ^ flip != d.parity:
                    continue
                q=c.restrict(None if d.lo is None else d.lo-shift,
                             None if d.hi is None else d.hi-shift)
                if q is not None:
                    delta=None if a.delta is None or b.delta is None else tuple(
                        u+v for u,v in zip(a.delta,b.delta,strict=True))
                    out.append(Region(q,delta))
        result=tuple(out)
    return result
