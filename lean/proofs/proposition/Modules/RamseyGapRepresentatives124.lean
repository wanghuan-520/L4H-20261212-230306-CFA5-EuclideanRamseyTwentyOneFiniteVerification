import RamseyGapRepresentatives120

def ramseyRepresentatives124 : List GapRepresentative := [
  ⟨49, 4, 21, 2, 9, 11, 1⟩,
  ⟨49, 5, 12, 1, 0, 7, 2⟩,
  ⟨49, 6, 11, 1, 0, 10, 4⟩,
  ⟨49, 8, 53, 5, 9, 11, 1⟩
]

theorem ramseyRepresentatives124Valid : ramseyRepresentatives124.all GapRepresentative.valid = true := by
  decide +kernel
