import RamseyGapRepresentatives188

def ramseyRepresentatives192 : List GapRepresentative := [
  ⟨57, 92, 62, 5, 0, 10, 9⟩,
  ⟨58, 5, 23, 2, 5, 7, 1⟩,
  ⟨58, 7, 94, 7, 1, 15, 6⟩,
  ⟨58, 11, 1092, 85, 1, 18, 16⟩
]

theorem ramseyRepresentatives192Valid : ramseyRepresentatives192.all GapRepresentative.valid = true := by
  decide +kernel
