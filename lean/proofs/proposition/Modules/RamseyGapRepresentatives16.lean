import RamseyGapRepresentatives12

def ramseyRepresentatives16 : List GapRepresentative := [
  ⟨22, 2, 30, 7, 0, 14, 5⟩,
  ⟨22, 3, 24, 5, 7, 9, 1⟩,
  ⟨23, 2, 9, 2, 5, 7, 1⟩,
  ⟨23, 3, 97, 20, 1, 5, 3⟩
]

theorem ramseyRepresentatives16Valid : ramseyRepresentatives16.all GapRepresentative.valid = true := by
  decide +kernel
