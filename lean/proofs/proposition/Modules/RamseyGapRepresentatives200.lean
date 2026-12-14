import RamseyGapRepresentatives196

def ramseyRepresentatives200 : List GapRepresentative := [
  ⟨59, 8, 64, 5, 7, 9, 1⟩,
  ⟨59, 10, 35, 3, 1, 7, 4⟩,
  ⟨59, 11, 64, 5, 8, 9, 0⟩,
  ⟨59, 71, 94, 7, 0, 14, 1⟩
]

theorem ramseyRepresentatives200Valid : ramseyRepresentatives200.all GapRepresentative.valid = true := by
  decide +kernel
