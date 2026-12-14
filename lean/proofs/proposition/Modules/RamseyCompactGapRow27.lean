import RamseyGapRepresentatives

private def compactRow27Part0 : List CompactGapCertificate := [
  .rejected 0 1 0,
  .rejected 6 7 0,
  .rejected 9 11 0,
  .byReference 6 1 0,
  .rejected 9 11 1,
  .byReference 6 1 29,
  .rejected 3 4 0,
  .rejected 7 8 0,
  .rejected 7 8 0,
  .rejected 0 1 0,
  .rejected 9 10 0,
  .rejected 7 9 1,
  .rejected 5 6 0,
  .rejected 7 8 0,
  .rejected 7 8 0,
  .rejected 0 1 0,
  .rejected 5 7 0,
  .rejected 0 2 0,
  .rejected 0 1 0,
  .rejected 3 4 0,
  .rejected 4 6 1,
  .rejected 3 4 0,
  .rejected 9 10 0,
  .rejected 6 7 0,
  .rejected 0 2 0,
  .rejected 7 9 0,
  .rejected 7 9 1,
  .rejected 0 1 0,
  .rejected 0 2 1,
  .rejected 1 3 1,
  .rejected 0 1 0,
  .rejected 9 10 0
]

private theorem compactRow27Part0Valid : compactGapChunkValid ramseyRepresentatives 27 0 compactRow27Part0 = true := by
  decide +kernel

private def compactRow27Part32 : List CompactGapCertificate := [
  .rejected 6 7 0,
  .rejected 8 10 0,
  .rejected 9 10 0,
  .rejected 9 10 0,
  .rejected 0 1 0,
  .rejected 0 1 0,
  .rejected 7 9 0,
  .rejected 8 9 0,
  .byReference 6 1 30,
  .rejected 0 1 0,
  .rejected 7 9 0,
  .rejected 9 11 0,
  .rejected 9 10 0,
  .rejected 0 1 0,
  .rejected 6 7 0,
  .rejected 5 6 0,
  .rejected 8 9 0,
  .rejected 0 1 0,
  .rejected 6 8 1,
  .rejected 0 2 1,
  .rejected 0 1 0,
  .rejected 6 8 0,
  .rejected 0 1 0,
  .rejected 9 10 0,
  .rejected 5 7 1,
  .rejected 5 6 0,
  .rejected 0 1 0,
  .rejected 9 10 0,
  .rejected 0 1 0,
  .rejected 7 8 0,
  .rejected 6 7 0,
  .rejected 0 1 0
]

private theorem compactRow27Part32Valid : compactGapChunkValid ramseyRepresentatives 27 32 compactRow27Part32 = true := by
  decide +kernel

private def compactRow27Part64 : List CompactGapCertificate := [
  .rejected 3 4 0,
  .rejected 3 10 6,
  .rejected 8 9 0,
  .rejected 7 8 0,
  .rejected 7 8 0,
  .rejected 8 9 0,
  .rejected 3 10 1,
  .rejected 3 4 0,
  .rejected 0 1 0,
  .rejected 6 7 0,
  .rejected 7 8 0,
  .rejected 0 1 0,
  .rejected 9 10 0,
  .rejected 0 1 0,
  .rejected 5 6 0,
  .rejected 5 7 0,
  .rejected 9 10 0,
  .rejected 0 1 0,
  .rejected 6 8 1,
  .rejected 0 1 0,
  .rejected 0 2 0,
  .rejected 6 8 0,
  .rejected 0 1 0,
  .rejected 8 9 0,
  .rejected 5 6 0,
  .rejected 6 7 0,
  .rejected 0 1 0,
  .rejected 9 10 0,
  .rejected 9 11 1,
  .rejected 7 9 0,
  .rejected 0 1 0,
  .byReference 6 1 30
]

private theorem compactRow27Part64Valid : compactGapChunkValid ramseyRepresentatives 27 64 compactRow27Part64 = true := by
  decide +kernel

private def compactRow27Part96 : List CompactGapCertificate := [
  .rejected 8 9 0,
  .rejected 7 9 1,
  .rejected 0 1 0,
  .rejected 0 1 0,
  .rejected 9 10 0,
  .rejected 9 10 0,
  .rejected 8 10 1,
  .rejected 6 7 0,
  .rejected 9 10 0,
  .rejected 0 1 0,
  .rejected 1 3 0,
  .rejected 0 2 0,
  .rejected 0 1 0,
  .rejected 7 9 0,
  .rejected 7 9 1,
  .rejected 0 2 1,
  .rejected 6 7 0,
  .rejected 9 10 0,
  .rejected 3 4 0,
  .rejected 4 6 0,
  .rejected 3 4 0,
  .rejected 0 1 0,
  .rejected 0 2 0,
  .rejected 5 7 1,
  .rejected 0 1 0,
  .rejected 7 8 0,
  .rejected 7 8 0,
  .rejected 5 6 0,
  .rejected 7 9 0,
  .rejected 9 10 0,
  .rejected 0 1 0,
  .rejected 7 8 0
]

private theorem compactRow27Part96Valid : compactGapChunkValid ramseyRepresentatives 27 96 compactRow27Part96 = true := by
  decide +kernel

private def compactRow27Part128 : List CompactGapCertificate := [
  .rejected 7 8 0,
  .rejected 3 4 0,
  .byReference 6 1 29,
  .rejected 9 11 0,
  .byReference 6 1 0,
  .rejected 9 11 1,
  .rejected 6 7 0
]

private theorem compactRow27Part128Valid : compactGapChunkValid ramseyRepresentatives 27 128 compactRow27Part128 = true := by
  decide +kernel

def ramseyCompactGapRow27 : List CompactGapCertificate :=
  compactRow27Part0 ++ compactRow27Part32 ++ compactRow27Part64 ++ compactRow27Part96 ++ compactRow27Part128

theorem ramseyCompactGapRow27Valid : compactGapRowValid ramseyRepresentatives 27 ramseyCompactGapRow27 = true := by
  unfold ramseyCompactGapRow27
  try simp only [List.append_assoc]
  apply compactGapRow_of_chunk rfl
  refine compactGapChunk_append compactRow27Part0Valid ?_
  refine compactGapChunk_append compactRow27Part32Valid ?_
  refine compactGapChunk_append compactRow27Part64Valid ?_
  refine compactGapChunk_append compactRow27Part96Valid ?_
  exact compactRow27Part128Valid
