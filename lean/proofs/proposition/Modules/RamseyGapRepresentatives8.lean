import RamseyGapRepresentatives4

def ramseyRepresentatives8 : List GapRepresentative := [
  ⟨17, 41, 4, 1, 2, 7, 4⟩,
  ⟨18, 3, 18, 5, 0, 3, 2⟩,
  ⟨18, 29, 4, 1, 0, 10, 2⟩,
  ⟨21, 2, 78, 17, 0, 17, 9⟩
]

theorem ramseyRepresentatives8Valid : ramseyRepresentatives8.all GapRepresentative.valid = true := by
  decide +kernel
