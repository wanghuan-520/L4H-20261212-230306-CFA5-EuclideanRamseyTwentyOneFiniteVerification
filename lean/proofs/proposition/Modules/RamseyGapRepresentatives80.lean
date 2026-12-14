import RamseyGapRepresentatives76

def ramseyRepresentatives80 : List GapRepresentative := [
  ⟨39, 80, 9, 1, 0, 3, 2⟩,
  ⟨39, 95, 9, 1, 1, 4, 1⟩,
  ⟨40, 7, 364, 45, 0, 18, 17⟩,
  ⟨40, 59, 123, 14, 1, 15, 8⟩
]

theorem ramseyRepresentatives80Valid : ramseyRepresentatives80.all GapRepresentative.valid = true := by
  decide +kernel
