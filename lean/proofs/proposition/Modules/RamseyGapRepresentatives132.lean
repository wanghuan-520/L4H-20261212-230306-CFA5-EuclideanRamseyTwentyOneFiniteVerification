import RamseyGapRepresentatives128

def ramseyRepresentatives132 : List GapRepresentative := [
  ⟨49, 79, 54, 5, 0, 7, 5⟩,
  ⟨49, 118, 119, 10, 2, 12, 1⟩,
  ⟨50, 5, 12, 1, 6, 8, 1⟩,
  ⟨50, 7, 164, 15, 3, 15, 5⟩
]

theorem ramseyRepresentatives132Valid : ramseyRepresentatives132.all GapRepresentative.valid = true := by
  decide +kernel
