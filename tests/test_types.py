"""PyRattle's public decorators must preserve argument and return types."""

import subprocess
import sys
from pathlib import Path


def test_ty_checks_decorated_parameters(tmp_path):
    source = tmp_path / "client.py"
    source.write_text("""from pyrattle_verify import ensures, requires, verified

@verified
@requires(lambda x: x > 0)
@ensures(lambda result: result > 0)
def identity(x: int) -> int:
    return x

ok: int = identity(x=1)
bad: int = identity("bad")
""")
    result = subprocess.run(
        [
            str(Path(sys.executable).with_name("ty")),
            "check",
            "--output-format",
            "concise",
            "--python",
            sys.executable,
            str(source),
        ],
        check=False,
        capture_output=True,
        text=True,
    )
    diagnostics = result.stdout + result.stderr
    assert result.returncode == 1, diagnostics
    assert diagnostics.count("error[") == 1, diagnostics
    assert "invalid-argument-type" in diagnostics
