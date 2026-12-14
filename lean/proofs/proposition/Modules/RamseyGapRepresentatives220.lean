import RamseyGapRepresentatives216

def ramseyRepresentatives220 : List GapRepresentative := [
  ⟨61, 23, 15, 1, 9, 10, 0⟩,
  ⟨61, 70, 100, 7, 3, 10, 2⟩,
  ⟨61, 90, 93, 7, 1, 15, 8⟩,
  ⟨61, 98, 14, 1, 1, 11, 9⟩
]

theorem ramseyRepresentatives220Valid : ramseyRepresentatives220.all GapRepresentative.valid = true := by
  decide +kernel
