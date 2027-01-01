"""Tests for the evidence inventory, independent of the local Lean build."""
from pathlib import Path
from tempfile import TemporaryDirectory
from unittest import TestCase, main
from unittest.mock import patch
import importlib.util

path = Path(__file__).with_name("generate-granular-matrix.py")
spec = importlib.util.spec_from_file_location("granular_matrix", path)
matrix = importlib.util.module_from_spec(spec)
spec.loader.exec_module(matrix)


class EvidenceTests(TestCase):
    capability = "Justification.ObjectReflectionCalibration"
    header = "section\tcapability\tprofile\tevidence\n"
    checked = "[✓ PRA](adapter/Exact.lean#L20)"

    def read(self, rows):
        with TemporaryDirectory() as tmp:
            root = Path(tmp)
            (root / "GRANULAR_EVIDENCE.tsv").write_text(
                self.header + "\n".join("\t".join(row) for row in rows) + "\n"
            )
            with patch.object(matrix, "ROOT", root):
                return matrix.load_evidence({self.capability})

    def row(self, value=None, section="theory", capability=None, profile="PA ε₀"):
        return (section, capability or self.capability, profile, value or self.checked)

    def test_checked_cell_preserved(self):
        result = self.read([self.row()])
        self.assertEqual(result[("theory", self.capability, "PA ε₀")], self.checked)

    def test_duplicate_rejected(self):
        with self.assertRaisesRegex(SystemExit, "duplicate evidence cell"):
            self.read([self.row(), self.row()])

    def test_unknown_capability_rejected(self):
        with self.assertRaisesRegex(SystemExit, "unknown evidence scope"):
            self.read([self.row(capability="Unknown")])

    def test_unknown_profile_rejected(self):
        with self.assertRaisesRegex(SystemExit, "unknown evidence scope"):
            self.read([self.row(profile="Unregistered")])

    def test_unlinked_checkmark_rejected(self):
        with self.assertRaisesRegex(SystemExit, "checked cell without source link"):
            self.read([self.row("✓")])

    def test_missing_vs_inapplicable(self):
        result = self.read([self.row("N/A")])
        self.assertEqual(result[("theory", self.capability, "PA ε₀")], "N/A")
        self.assertIn("0 populated theory-profile cells", matrix.summary([self.capability], result))

    def test_mixed_cell_is_counted_once(self):
        result = self.read([self.row(self.checked + " / [●](paper.md)")])
        report = matrix.summary([self.capability], result)
        self.assertIn("1 populated theory-profile cells", report)
        self.assertIn("| PA (ε₀) | 1 | 0 | 0 | 1 |", report)

    def test_scope_not_in_primary_count(self):
        result = self.read([self.row(section="reading", profile="Mathematical evidence")])
        self.assertIn("0 populated theory-profile cells", matrix.summary([self.capability], result))


if __name__ == "__main__":
    main()
