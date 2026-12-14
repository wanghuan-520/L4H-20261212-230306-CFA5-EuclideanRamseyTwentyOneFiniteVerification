import RamseyGapRepresentatives72

def ramseyRepresentatives76 : List GapRepresentative := [
  ⟨38, 78, 134, 15, 3, 9, 2⟩,
  ⟨39, 5, 33, 4, 1, 5, 3⟩,
  ⟨39, 7, 133, 15, 0, 18, 17⟩,
  ⟨39, 47, 9, 1, 9, 11, 0⟩
]

theorem ramseyRepresentatives76Valid : ramseyRepresentatives76.all GapRepresentative.valid = true := by
  decide +kernel
