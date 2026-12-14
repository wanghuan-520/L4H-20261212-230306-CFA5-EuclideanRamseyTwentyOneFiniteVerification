import RamseyGapRepresentatives260

def ramseyRepresentativeList : List GapRepresentative :=
  ramseyRepresentatives0 ++
  ramseyRepresentatives4 ++
  ramseyRepresentatives8 ++
  ramseyRepresentatives12 ++
  ramseyRepresentatives16 ++
  ramseyRepresentatives20 ++
  ramseyRepresentatives24 ++
  ramseyRepresentatives28 ++
  ramseyRepresentatives32 ++
  ramseyRepresentatives36 ++
  ramseyRepresentatives40 ++
  ramseyRepresentatives44 ++
  ramseyRepresentatives48 ++
  ramseyRepresentatives52 ++
  ramseyRepresentatives56 ++
  ramseyRepresentatives60 ++
  ramseyRepresentatives64 ++
  ramseyRepresentatives68 ++
  ramseyRepresentatives72 ++
  ramseyRepresentatives76 ++
  ramseyRepresentatives80 ++
  ramseyRepresentatives84 ++
  ramseyRepresentatives88 ++
  ramseyRepresentatives92 ++
  ramseyRepresentatives96 ++
  ramseyRepresentatives100 ++
  ramseyRepresentatives104 ++
  ramseyRepresentatives108 ++
  ramseyRepresentatives112 ++
  ramseyRepresentatives116 ++
  ramseyRepresentatives120 ++
  ramseyRepresentatives124 ++
  ramseyRepresentatives128 ++
  ramseyRepresentatives132 ++
  ramseyRepresentatives136 ++
  ramseyRepresentatives140 ++
  ramseyRepresentatives144 ++
  ramseyRepresentatives148 ++
  ramseyRepresentatives152 ++
  ramseyRepresentatives156 ++
  ramseyRepresentatives160 ++
  ramseyRepresentatives164 ++
  ramseyRepresentatives168 ++
  ramseyRepresentatives172 ++
  ramseyRepresentatives176 ++
  ramseyRepresentatives180 ++
  ramseyRepresentatives184 ++
  ramseyRepresentatives188 ++
  ramseyRepresentatives192 ++
  ramseyRepresentatives196 ++
  ramseyRepresentatives200 ++
  ramseyRepresentatives204 ++
  ramseyRepresentatives208 ++
  ramseyRepresentatives212 ++
  ramseyRepresentatives216 ++
  ramseyRepresentatives220 ++
  ramseyRepresentatives224 ++
  ramseyRepresentatives228 ++
  ramseyRepresentatives232 ++
  ramseyRepresentatives236 ++
  ramseyRepresentatives240 ++
  ramseyRepresentatives244 ++
  ramseyRepresentatives248 ++
  ramseyRepresentatives252 ++
  ramseyRepresentatives256 ++
  ramseyRepresentatives260

def ramseyRepresentatives : Array GapRepresentative :=
  ramseyRepresentativeList.toArray

theorem ramseyRepresentativeListValid : ramseyRepresentativeList.all GapRepresentative.valid = true := by
  simp only [ramseyRepresentativeList, List.all_append,
    ramseyRepresentatives0Valid,
    ramseyRepresentatives4Valid,
    ramseyRepresentatives8Valid,
    ramseyRepresentatives12Valid,
    ramseyRepresentatives16Valid,
    ramseyRepresentatives20Valid,
    ramseyRepresentatives24Valid,
    ramseyRepresentatives28Valid,
    ramseyRepresentatives32Valid,
    ramseyRepresentatives36Valid,
    ramseyRepresentatives40Valid,
    ramseyRepresentatives44Valid,
    ramseyRepresentatives48Valid,
    ramseyRepresentatives52Valid,
    ramseyRepresentatives56Valid,
    ramseyRepresentatives60Valid,
    ramseyRepresentatives64Valid,
    ramseyRepresentatives68Valid,
    ramseyRepresentatives72Valid,
    ramseyRepresentatives76Valid,
    ramseyRepresentatives80Valid,
    ramseyRepresentatives84Valid,
    ramseyRepresentatives88Valid,
    ramseyRepresentatives92Valid,
    ramseyRepresentatives96Valid,
    ramseyRepresentatives100Valid,
    ramseyRepresentatives104Valid,
    ramseyRepresentatives108Valid,
    ramseyRepresentatives112Valid,
    ramseyRepresentatives116Valid,
    ramseyRepresentatives120Valid,
    ramseyRepresentatives124Valid,
    ramseyRepresentatives128Valid,
    ramseyRepresentatives132Valid,
    ramseyRepresentatives136Valid,
    ramseyRepresentatives140Valid,
    ramseyRepresentatives144Valid,
    ramseyRepresentatives148Valid,
    ramseyRepresentatives152Valid,
    ramseyRepresentatives156Valid,
    ramseyRepresentatives160Valid,
    ramseyRepresentatives164Valid,
    ramseyRepresentatives168Valid,
    ramseyRepresentatives172Valid,
    ramseyRepresentatives176Valid,
    ramseyRepresentatives180Valid,
    ramseyRepresentatives184Valid,
    ramseyRepresentatives188Valid,
    ramseyRepresentatives192Valid,
    ramseyRepresentatives196Valid,
    ramseyRepresentatives200Valid,
    ramseyRepresentatives204Valid,
    ramseyRepresentatives208Valid,
    ramseyRepresentatives212Valid,
    ramseyRepresentatives216Valid,
    ramseyRepresentatives220Valid,
    ramseyRepresentatives224Valid,
    ramseyRepresentatives228Valid,
    ramseyRepresentatives232Valid,
    ramseyRepresentatives236Valid,
    ramseyRepresentatives240Valid,
    ramseyRepresentatives244Valid,
    ramseyRepresentatives248Valid,
    ramseyRepresentatives252Valid,
    ramseyRepresentatives256Valid,
    ramseyRepresentatives260Valid, Bool.and_self]
