import RamseyGapRepresentatives108

def ramseyRepresentatives112 : List GapRepresentative := [
  ⟨46, 112, 54, 5, 9, 11, 0⟩,
  ⟨47, 4, 19, 2, 5, 7, 1⟩,
  ⟨47, 5, 11, 1, 9, 11, 1⟩,
  ⟨47, 6, 199, 20, 1, 5, 3⟩
]

theorem ramseyRepresentatives112Valid : ramseyRepresentatives112.all GapRepresentative.valid = true := by
  decide +kernel
