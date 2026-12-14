import RamseyGapRepresentatives184

def ramseyRepresentatives188 : List GapRepresentative := [
  ⟨57, 22, 69, 5, 9, 11, 0⟩,
  ⟨57, 65, 27, 2, 9, 11, 0⟩,
  ⟨57, 67, 68, 5, 5, 7, 0⟩,
  ⟨57, 91, 64, 5, 1, 13, 7⟩
]

theorem ramseyRepresentatives188Valid : ramseyRepresentatives188.all GapRepresentative.valid = true := by
  decide +kernel
