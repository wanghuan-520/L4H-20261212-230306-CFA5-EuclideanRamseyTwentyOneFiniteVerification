import RamseyGapRepresentatives132

def ramseyRepresentatives136 : List GapRepresentative := [
  ⟨50, 9, 518, 45, 0, 18, 17⟩,
  ⟨50, 19, 12, 1, 8, 9, 0⟩,
  ⟨50, 57, 119, 10, 9, 11, 0⟩,
  ⟨51, 4, 56, 5, 9, 11, 1⟩
]

theorem ramseyRepresentatives136Valid : ramseyRepresentatives136.all GapRepresentative.valid = true := by
  decide +kernel
