import RamseyGapRepresentatives92

def ramseyRepresentatives96 : List GapRepresentative := [
  ⟨43, 7, 47, 5, 9, 11, 1⟩,
  ⟨43, 8, 47, 5, 8, 9, 0⟩,
  ⟨43, 69, 10, 1, 1, 11, 9⟩,
  ⟨44, 5, 10, 1, 0, 4, 1⟩
]

theorem ramseyRepresentatives96Valid : ramseyRepresentatives96.all GapRepresentative.valid = true := by
  decide +kernel
