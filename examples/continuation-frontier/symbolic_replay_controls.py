"""Verify that the replay rejects wrong identity and VM observation under -O."""
from unittest.mock import patch
import sys
import symbolic_bytecode as replay


def must_refuse(field, value, prefix):
    with patch.object(replay, field, value):
        try:
            replay.main()
        except ValueError as err:
            if not str(err).startswith(prefix):
                raise
        else:
            raise RuntimeError('negative control was accepted')


if __name__ == '__main__':
    if sys.flags.optimize < 1:
        raise RuntimeError('this control requires optimized Python')
    must_refuse('old', replay.replacement, 'compiled artifact identity mismatch')
    must_refuse('observed', lambda *_: ((0, 0), ()), 'VM mismatch:')
    print('optimized Python: two injected identity and observation errors refused')
