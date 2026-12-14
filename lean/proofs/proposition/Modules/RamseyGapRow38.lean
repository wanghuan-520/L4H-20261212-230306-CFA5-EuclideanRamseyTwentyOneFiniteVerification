import RamseyGapCheck

private def row38Part0 : List GapCertificate := [
  .rejected 0 1 0,
  .rejected 3 4 0,
  .rejected 8 9 0,
  .accepted 42 5 9 11 1,
  .accepted 9 1 9 11 1,
  .accepted 8 1 0 4 3,
  .rejected 9 11 1,
  .accepted 43 5 8 9 0,
  .rejected 9 10 0,
  .rejected 0 1 0,
  .rejected 0 1 0,
  .rejected 9 10 0,
  .rejected 8 10 1,
  .rejected 9 11 1,
  .rejected 9 10 0,
  .rejected 9 11 0,
  .rejected 0 2 1,
  .rejected 5 6 0,
  .rejected 4 5 0,
  .rejected 0 2 0,
  .rejected 0 1 0,
  .rejected 0 1 0,
  .rejected 5 6 0,
  .rejected 8 10 0,
  .rejected 0 2 1,
  .rejected 2 3 0,
  .rejected 8 9 0,
  .rejected 0 1 0,
  .rejected 9 10 0,
  .rejected 4 5 0,
  .rejected 0 1 0,
  .rejected 9 10 0]

private theorem row38Part0Valid : gapChunkValid 38 0 row38Part0 = true := by
  decide +kernel

private def row38Part32 : List GapCertificate := [
  .rejected 4 5 0,
  .rejected 9 10 0,
  .rejected 7 8 0,
  .rejected 8 9 0,
  .rejected 8 9 0,
  .rejected 5 6 0,
  .rejected 0 1 0,
  .rejected 4 5 0,
  .rejected 0 1 0,
  .rejected 8 10 0,
  .rejected 3 4 0,
  .rejected 9 10 0,
  .rejected 1 6 2,
  .rejected 6 7 0,
  .rejected 9 11 0,
  .rejected 2 4 1,
  .rejected 2 4 0,
  .rejected 7 9 0,
  .rejected 0 1 0,
  .rejected 7 8 0,
  .rejected 0 1 0,
  .rejected 4 6 0,
  .rejected 3 4 0,
  .rejected 8 9 0,
  .accepted 60 7 1 15 8,
  .rejected 0 1 0,
  .rejected 9 10 0,
  .rejected 7 9 1,
  .rejected 0 1 0,
  .accepted 44 5 1 11 9,
  .rejected 9 10 0,
  .rejected 0 1 0]

private theorem row38Part32Valid : gapChunkValid 38 32 row38Part32 = true := by
  decide +kernel

private def row38Part64 : List GapCertificate := [
  .rejected 4 5 0,
  .rejected 7 9 1,
  .rejected 9 10 0,
  .rejected 6 8 1,
  .rejected 7 9 0,
  .rejected 0 1 0,
  .rejected 0 1 0,
  .rejected 0 2 0,
  .rejected 4 6 0,
  .rejected 0 1 0,
  .rejected 9 10 0,
  .rejected 4 5 0,
  .rejected 0 1 0,
  .rejected 7 8 0,
  .accepted 134 15 3 9 2,
  .rejected 0 2 0,
  .rejected 0 1 0,
  .rejected 7 8 0,
  .rejected 5 6 0,
  .rejected 9 10 0,
  .rejected 0 1 0,
  .rejected 8 9 0,
  .rejected 7 8 0,
  .rejected 0 2 0,
  .rejected 2 3 0,
  .rejected 6 7 0,
  .rejected 0 1 0,
  .rejected 0 4 3,
  .rejected 9 11 0,
  .rejected 8 9 0,
  .rejected 9 10 0,
  .rejected 0 1 0]

private theorem row38Part64Valid : gapChunkValid 38 64 row38Part64 = true := by
  decide +kernel

private def row38Part96 : List GapCertificate := [
  .rejected 9 10 0,
  .rejected 8 9 0,
  .rejected 9 11 1,
  .rejected 0 4 3,
  .rejected 0 1 0,
  .rejected 6 7 0,
  .rejected 2 3 0,
  .rejected 0 2 0,
  .rejected 7 8 0,
  .rejected 8 9 0,
  .rejected 0 1 0,
  .rejected 9 10 0,
  .rejected 5 6 0,
  .rejected 7 8 0,
  .rejected 0 1 0,
  .rejected 0 2 1,
  .accepted 134 15 3 9 1,
  .rejected 7 8 0,
  .rejected 0 1 0,
  .rejected 4 5 0,
  .rejected 9 10 0,
  .rejected 0 1 0,
  .rejected 4 6 1,
  .rejected 0 2 0,
  .rejected 0 1 0,
  .rejected 0 1 0,
  .rejected 7 9 1,
  .rejected 6 8 0,
  .rejected 9 10 0,
  .rejected 7 9 0,
  .rejected 4 5 0,
  .rejected 0 1 0]

private theorem row38Part96Valid : gapChunkValid 38 96 row38Part96 = true := by
  decide +kernel

private def row38Part128 : List GapCertificate := [
  .rejected 9 10 0,
  .accepted 44 5 1 11 6,
  .rejected 0 1 0,
  .rejected 7 9 0,
  .rejected 9 10 0,
  .rejected 0 1 0,
  .accepted 60 7 1 15 13,
  .rejected 8 9 0,
  .rejected 3 4 0,
  .rejected 4 6 1,
  .rejected 0 1 0,
  .rejected 7 8 0,
  .rejected 0 1 0,
  .rejected 7 9 0,
  .rejected 2 4 1,
  .rejected 2 4 0,
  .rejected 9 11 1,
  .rejected 6 7 0,
  .rejected 1 6 3,
  .rejected 9 10 0,
  .rejected 3 4 0,
  .rejected 8 10 1,
  .rejected 0 1 0,
  .rejected 4 5 0,
  .rejected 0 1 0,
  .rejected 5 6 0,
  .rejected 8 9 0,
  .rejected 8 9 0,
  .rejected 7 8 0,
  .rejected 9 10 0,
  .rejected 4 5 0,
  .rejected 9 10 0]

private theorem row38Part128Valid : gapChunkValid 38 128 row38Part128 = true := by
  decide +kernel

private def row38Part160 : List GapCertificate := [
  .rejected 0 1 0,
  .rejected 4 5 0,
  .rejected 9 10 0,
  .rejected 0 1 0,
  .rejected 8 9 0,
  .rejected 2 3 0,
  .rejected 0 2 0,
  .rejected 8 10 0,
  .rejected 5 6 0,
  .rejected 0 1 0,
  .rejected 0 1 0,
  .rejected 0 2 0,
  .rejected 4 5 0,
  .rejected 5 6 0,
  .rejected 0 2 0,
  .rejected 9 11 0,
  .rejected 9 10 0,
  .rejected 9 11 0,
  .rejected 8 10 0,
  .rejected 9 10 0,
  .rejected 0 1 0,
  .rejected 0 1 0,
  .rejected 9 10 0,
  .accepted 43 5 8 9 0,
  .rejected 9 11 0,
  .accepted 8 1 0 4 3,
  .accepted 9 1 9 11 0,
  .accepted 42 5 9 11 0,
  .rejected 8 9 0,
  .rejected 3 4 0]

private theorem row38Part160Valid : gapChunkValid 38 160 row38Part160 = true := by
  decide +kernel

def ramseyGapRow38 : List GapCertificate :=
  row38Part0 ++ row38Part32 ++ row38Part64 ++ row38Part96 ++ row38Part128 ++ row38Part160

theorem ramseyGapRow38Valid : gapRowValid 38 ramseyGapRow38 = true := by
  unfold ramseyGapRow38
  try simp only [List.append_assoc]
  apply gapRow_of_chunk rfl
  refine gapChunk_append row38Part0Valid ?_
  refine gapChunk_append row38Part32Valid ?_
  refine gapChunk_append row38Part64Valid ?_
  refine gapChunk_append row38Part96Valid ?_
  refine gapChunk_append row38Part128Valid ?_
  exact row38Part160Valid
