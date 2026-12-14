import RamseyGapRepresentatives212

def ramseyRepresentatives216 : List GapRepresentative := [
  ⟨61, 8, 257, 20, 1, 5, 3⟩,
  ⟨61, 9, 73, 5, 9, 11, 1⟩,
  ⟨61, 10, 13, 1, 9, 11, 1⟩,
  ⟨61, 11, 637, 45, 0, 18, 17⟩
]

theorem ramseyRepresentatives216Valid : ramseyRepresentatives216.all GapRepresentative.valid = true := by
  decide +kernel
