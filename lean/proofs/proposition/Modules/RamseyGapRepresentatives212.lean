import RamseyGapRepresentatives208

def ramseyRepresentatives212 : List GapRepresentative := [
  ⟨60, 97, 68, 5, 9, 10, 0⟩,
  ⟨61, 5, 13, 1, 9, 11, 1⟩,
  ⟨61, 6, 72, 5, 6, 8, 1⟩,
  ⟨61, 7, 14, 1, 6, 8, 1⟩
]

theorem ramseyRepresentatives212Valid : ramseyRepresentatives212.all GapRepresentative.valid = true := by
  decide +kernel
