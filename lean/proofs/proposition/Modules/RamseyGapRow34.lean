import RamseyGapCheck

private def row34Part0 : List GapCertificate := [
  .rejected 0 1 0,
  .rejected 4 5 0,
  .rejected 9 10 0,
  .accepted 13 2 5 7 1,
  .accepted 8 1 6 8 1,
  .accepted 8 1 9 11 1,
  .accepted 322 45 0 18 17,
  .rejected 8 10 0,
  .rejected 6 7 0,
  .rejected 6 7 0,
  .rejected 9 11 0,
  .rejected 8 10 1,
  .rejected 9 11 1,
  .accepted 8 1 8 9 0,
  .rejected 1 3 0,
  .rejected 5 6 0,
  .rejected 4 5 0,
  .rejected 0 2 0,
  .rejected 4 5 0,
  .rejected 0 1 0,
  .rejected 1 8 5,
  .rejected 0 2 0,
  .rejected 2 4 1,
  .rejected 8 9 0,
  .rejected 3 4 0,
  .rejected 9 10 0,
  .rejected 0 1 0,
  .rejected 2 4 1,
  .rejected 6 7 0,
  .rejected 6 8 0,
  .rejected 4 7 2,
  .rejected 0 1 0]

private theorem row34Part0Valid : gapChunkValid 34 0 row34Part0 = true := by
  decide +kernel

private def row34Part32 : List GapCertificate := [
  .rejected 5 7 0,
  .rejected 6 7 0,
  .rejected 0 1 0,
  .rejected 0 3 1,
  .rejected 4 5 0,
  .rejected 9 10 0,
  .rejected 5 6 0,
  .accepted 278 35 3 10 2,
  .accepted 8 1 0 1 0,
  .accepted 8 1 9 11 0,
  .rejected 4 6 0,
  .rejected 4 6 1,
  .rejected 7 9 0,
  .rejected 7 8 0,
  .rejected 6 7 0,
  .rejected 4 6 1,
  .rejected 4 5 0,
  .rejected 5 6 0,
  .rejected 2 16 6,
  .rejected 0 1 0,
  .rejected 9 10 0,
  .rejected 7 9 0,
  .rejected 9 11 0,
  .accepted 8 1 0 4 1,
  .rejected 5 6 0,
  .rejected 0 1 0,
  .rejected 7 9 1,
  .rejected 9 10 0,
  .rejected 8 10 1,
  .rejected 7 9 0,
  .rejected 5 6 0,
  .rejected 6 8 1]

private theorem row34Part32Valid : gapChunkValid 34 32 row34Part32 = true := by
  decide +kernel

private def row34Part64 : List GapCertificate := [
  .rejected 0 2 0,
  .rejected 3 4 0,
  .rejected 9 10 0,
  .rejected 4 5 0,
  .rejected 0 1 0,
  .rejected 9 10 0,
  .rejected 3 8 2,
  .rejected 0 2 1,
  .rejected 4 5 0,
  .rejected 0 1 0,
  .rejected 9 10 0,
  .rejected 9 10 0,
  .rejected 8 9 0,
  .rejected 7 8 0,
  .rejected 0 2 0,
  .rejected 8 9 0,
  .rejected 7 9 1,
  .rejected 1 2 0,
  .accepted 8 1 2 7 4,
  .rejected 9 10 0,
  .rejected 9 10 0,
  .rejected 0 1 0,
  .rejected 9 10 0,
  .rejected 9 10 0,
  .accepted 8 1 2 7 1,
  .rejected 1 2 0,
  .rejected 7 9 0,
  .rejected 8 9 0,
  .rejected 0 2 1,
  .rejected 7 8 0,
  .rejected 8 9 0,
  .rejected 9 10 0]

private theorem row34Part64Valid : gapChunkValid 34 64 row34Part64 = true := by
  decide +kernel

private def row34Part96 : List GapCertificate := [
  .rejected 9 10 0,
  .rejected 0 1 0,
  .rejected 4 5 0,
  .rejected 0 2 0,
  .rejected 3 8 3,
  .rejected 9 10 0,
  .rejected 0 1 0,
  .rejected 4 5 0,
  .rejected 9 10 0,
  .rejected 3 4 0,
  .rejected 0 2 1,
  .rejected 6 8 0,
  .rejected 5 6 0,
  .rejected 7 9 1,
  .rejected 8 10 0,
  .rejected 9 10 0,
  .rejected 7 9 0,
  .rejected 0 1 0,
  .rejected 5 6 0,
  .accepted 8 1 0 4 1,
  .rejected 9 11 1,
  .rejected 7 9 0,
  .rejected 9 10 0,
  .rejected 0 1 0,
  .rejected 2 16 1,
  .rejected 5 6 0,
  .rejected 4 5 0,
  .rejected 4 6 0,
  .rejected 6 7 0,
  .rejected 7 8 0,
  .rejected 7 9 1,
  .rejected 4 6 0]

private theorem row34Part96Valid : gapChunkValid 34 96 row34Part96 = true := by
  decide +kernel

private def row34Part128 : List GapCertificate := [
  .rejected 4 6 1,
  .accepted 8 1 9 11 1,
  .accepted 8 1 0 1 0,
  .accepted 278 35 3 10 5,
  .rejected 5 6 0,
  .rejected 9 10 0,
  .rejected 4 5 0,
  .rejected 0 3 2,
  .rejected 0 1 0,
  .rejected 6 7 0,
  .rejected 5 7 0,
  .rejected 0 1 0,
  .rejected 4 7 1,
  .rejected 6 8 1,
  .rejected 6 7 0,
  .rejected 2 4 0,
  .rejected 0 1 0,
  .rejected 9 10 0,
  .rejected 3 4 0,
  .rejected 8 9 0,
  .rejected 2 4 0,
  .rejected 0 2 1,
  .rejected 1 8 2,
  .rejected 0 1 0,
  .rejected 4 5 0,
  .rejected 0 2 0,
  .rejected 4 5 0,
  .rejected 5 6 0,
  .rejected 1 3 1,
  .accepted 8 1 8 9 0,
  .rejected 9 11 0,
  .rejected 8 10 0]

private theorem row34Part128Valid : gapChunkValid 34 128 row34Part128 = true := by
  decide +kernel

private def row34Part160 : List GapCertificate := [
  .rejected 9 11 1,
  .rejected 6 7 0,
  .rejected 6 7 0,
  .rejected 8 10 0,
  .accepted 322 45 0 18 10,
  .accepted 8 1 9 11 0,
  .accepted 8 1 6 8 0,
  .accepted 13 2 5 7 0,
  .rejected 9 10 0,
  .rejected 4 5 0]

private theorem row34Part160Valid : gapChunkValid 34 160 row34Part160 = true := by
  decide +kernel

def ramseyGapRow34 : List GapCertificate :=
  row34Part0 ++ row34Part32 ++ row34Part64 ++ row34Part96 ++ row34Part128 ++ row34Part160

theorem ramseyGapRow34Valid : gapRowValid 34 ramseyGapRow34 = true := by
  unfold ramseyGapRow34
  try simp only [List.append_assoc]
  apply gapRow_of_chunk rfl
  refine gapChunk_append row34Part0Valid ?_
  refine gapChunk_append row34Part32Valid ?_
  refine gapChunk_append row34Part64Valid ?_
  refine gapChunk_append row34Part96Valid ?_
  refine gapChunk_append row34Part128Valid ?_
  exact row34Part160Valid
