import RamseyGapRepresentatives180

def ramseyRepresentatives184 : List GapRepresentative := [
  ⟨57, 8, 62, 5, 3, 15, 5⟩,
  ⟨57, 9, 69, 5, 9, 11, 1⟩,
  ⟨57, 10, 35, 3, 0, 18, 17⟩,
  ⟨57, 11, 1157, 85, 1, 18, 16⟩
]

theorem ramseyRepresentatives184Valid : ramseyRepresentatives184.all GapRepresentative.valid = true := by
  decide +kernel
