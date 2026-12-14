import RamseyGapRepresentatives56

def ramseyRepresentatives60 : List GapRepresentative := [
  ⟨37, 3, 8, 1, 9, 11, 1⟩,
  ⟨37, 4, 17, 2, 9, 11, 1⟩,
  ⟨37, 5, 8, 1, 7, 9, 1⟩,
  ⟨37, 6, 41, 5, 9, 11, 1⟩
]

theorem ramseyRepresentatives60Valid : ramseyRepresentatives60.all GapRepresentative.valid = true := by
  decide +kernel
