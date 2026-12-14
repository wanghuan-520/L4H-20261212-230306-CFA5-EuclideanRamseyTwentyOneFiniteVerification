import RamseyGapRepresentatives

private def compactRow21Part0 : List CompactGapCertificate := [
  .rejected 0 1 0,
  .rejected 7 8 0,
  .byReference 78 17 11,
  .byReference 9 2 4,
  .byReference 403 85 12,
  .rejected 0 1 0,
  .rejected 9 10 0,
  .rejected 0 1 0,
  .byReference 5 1 13,
  .rejected 4 6 0,
  .rejected 0 1 0,
  .rejected 7 8 0,
  .rejected 8 9 0,
  .rejected 0 2 0,
  .rejected 0 1 0,
  .rejected 0 1 0,
  .rejected 4 5 0,
  .rejected 6 8 1,
  .rejected 9 10 0,
  .rejected 1 2 0,
  .rejected 0 1 0,
  .rejected 0 1 0,
  .rejected 3 5 0,
  .rejected 9 10 0,
  .byReference 24 5 14,
  .rejected 0 1 0,
  .rejected 2 4 1,
  .rejected 5 7 1,
  .rejected 0 1 0,
  .rejected 4 6 1,
  .rejected 0 1 0,
  .byReference 9 2 15
]

private theorem compactRow21Part0Valid : compactGapChunkValid ramseyRepresentatives 21 0 compactRow21Part0 = true := by
  decide +kernel

private def compactRow21Part32 : List CompactGapCertificate := [
  .rejected 9 10 0,
  .rejected 8 9 0,
  .rejected 9 10 0,
  .rejected 0 1 0,
  .rejected 9 10 0,
  .rejected 6 8 1,
  .rejected 1 2 0,
  .rejected 6 8 1,
  .rejected 0 1 0,
  .rejected 9 10 0,
  .rejected 0 1 0,
  .rejected 8 9 0,
  .rejected 4 6 0,
  .rejected 0 1 0,
  .rejected 5 7 0,
  .rejected 8 9 0,
  .rejected 0 2 1,
  .rejected 0 1 0,
  .rejected 0 1 0,
  .rejected 9 11 0,
  .rejected 9 10 0,
  .rejected 9 10 0,
  .rejected 9 11 1,
  .rejected 0 1 0,
  .rejected 0 1 0,
  .rejected 0 2 0,
  .rejected 8 9 0,
  .rejected 5 7 1,
  .rejected 0 1 0,
  .rejected 4 6 1,
  .rejected 8 9 0,
  .rejected 0 1 0
]

private theorem compactRow21Part32Valid : compactGapChunkValid ramseyRepresentatives 21 32 compactRow21Part32 = true := by
  decide +kernel

private def compactRow21Part64 : List CompactGapCertificate := [
  .rejected 9 10 0,
  .rejected 0 1 0,
  .rejected 6 8 0,
  .rejected 1 2 0,
  .rejected 6 8 0,
  .rejected 9 10 0,
  .rejected 0 1 0,
  .rejected 9 10 0,
  .rejected 8 9 0,
  .rejected 9 10 0,
  .byReference 9 2 15,
  .rejected 0 1 0,
  .rejected 4 6 0,
  .rejected 0 1 0,
  .rejected 5 7 0,
  .rejected 2 4 0,
  .rejected 0 1 0,
  .byReference 24 5 14,
  .rejected 9 10 0,
  .rejected 3 5 1,
  .rejected 0 1 0,
  .rejected 0 1 0,
  .rejected 1 2 0,
  .rejected 9 10 0,
  .rejected 6 8 0,
  .rejected 4 5 0,
  .rejected 0 1 0,
  .rejected 0 1 0,
  .rejected 0 2 0,
  .rejected 8 9 0,
  .rejected 7 8 0,
  .rejected 0 1 0
]

private theorem compactRow21Part64Valid : compactGapChunkValid ramseyRepresentatives 21 64 compactRow21Part64 = true := by
  decide +kernel

private def compactRow21Part96 : List CompactGapCertificate := [
  .rejected 4 6 1,
  .byReference 5 1 13,
  .rejected 0 1 0,
  .rejected 9 10 0,
  .rejected 0 1 0,
  .byReference 403 85 12,
  .byReference 9 2 4,
  .byReference 78 17 11,
  .rejected 7 8 0
]

private theorem compactRow21Part96Valid : compactGapChunkValid ramseyRepresentatives 21 96 compactRow21Part96 = true := by
  decide +kernel

def ramseyCompactGapRow21 : List CompactGapCertificate :=
  compactRow21Part0 ++ compactRow21Part32 ++ compactRow21Part64 ++ compactRow21Part96

theorem ramseyCompactGapRow21Valid : compactGapRowValid ramseyRepresentatives 21 ramseyCompactGapRow21 = true := by
  unfold ramseyCompactGapRow21
  try simp only [List.append_assoc]
  apply compactGapRow_of_chunk rfl
  refine compactGapChunk_append compactRow21Part0Valid ?_
  refine compactGapChunk_append compactRow21Part32Valid ?_
  refine compactGapChunk_append compactRow21Part64Valid ?_
  exact compactRow21Part96Valid
