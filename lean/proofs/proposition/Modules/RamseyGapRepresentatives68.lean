import RamseyGapRepresentatives64

def ramseyRepresentatives68 : List GapRepresentative := [
  ⟨37, 76, 133, 15, 3, 9, 2⟩,
  ⟨37, 90, 9, 1, 9, 11, 0⟩,
  ⟨38, 3, 42, 5, 9, 11, 1⟩,
  ⟨38, 4, 9, 1, 9, 11, 1⟩
]

theorem ramseyRepresentatives68Valid : ramseyRepresentatives68.all GapRepresentative.valid = true := by
  decide +kernel
