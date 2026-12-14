import RamseyGapRepresentatives80

def ramseyRepresentatives84 : List GapRepresentative := [
  ⟨41, 4, 162, 17, 0, 17, 9⟩,
  ⟨41, 5, 65, 7, 1, 15, 6⟩,
  ⟨41, 6, 47, 5, 9, 11, 1⟩,
  ⟨41, 7, 121, 15, 1, 7, 4⟩
]

theorem ramseyRepresentatives84Valid : ramseyRepresentatives84.all GapRepresentative.valid = true := by
  decide +kernel
