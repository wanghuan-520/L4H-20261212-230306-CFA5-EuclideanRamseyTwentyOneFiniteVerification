import RamseyGapRepresentatives192

def ramseyRepresentatives196 : List GapRepresentative := [
  ⟨58, 93, 68, 5, 1, 11, 9⟩,
  ⟨58, 119, 202, 15, 3, 9, 2⟩,
  ⟨59, 5, 12, 1, 5, 7, 1⟩,
  ⟨59, 7, 14, 1, 6, 8, 1⟩
]

theorem ramseyRepresentatives196Valid : ramseyRepresentatives196.all GapRepresentative.valid = true := by
  decide +kernel
