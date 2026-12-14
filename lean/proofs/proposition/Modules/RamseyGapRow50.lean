import RamseyGapCheck

private def row50Part0 : List GapCertificate := [
  .rejected 0 1 0,
  .rejected 1 2 0,
  .rejected 6 7 0,
  .rejected 9 10 0,
  .accepted 11 1 9 11 1,
  .accepted 12 1 6 8 1,
  .accepted 82 7 1 15 6,
  .accepted 164 15 3 15 5,
  .accepted 58 5 9 11 1,
  .accepted 518 45 0 18 17,
  .rejected 8 10 0,
  .rejected 3 4 0,
  .rejected 5 6 0,
  .rejected 7 8 0,
  .rejected 9 10 0,
  .rejected 9 11 0,
  .rejected 8 10 1,
  .rejected 9 11 1,
  .rejected 9 11 0,
  .accepted 12 1 8 9 0,
  .rejected 9 11 0,
  .rejected 0 2 0,
  .rejected 1 2 0,
  .rejected 2 3 0,
  .rejected 7 8 0,
  .rejected 0 2 0,
  .rejected 7 8 0,
  .rejected 8 9 0,
  .rejected 5 6 0,
  .rejected 5 6 0,
  .rejected 8 10 0,
  .rejected 0 2 0]

private theorem row50Part0Valid : gapChunkValid 50 0 row50Part0 = true := by
  decide +kernel

private def row50Part32 : List GapCertificate := [
  .rejected 5 7 1,
  .rejected 2 3 0,
  .rejected 8 9 0,
  .rejected 1 2 0,
  .rejected 2 3 0,
  .rejected 4 6 1,
  .rejected 4 5 0,
  .rejected 5 6 0,
  .rejected 6 8 1,
  .rejected 9 10 0,
  .rejected 4 5 0,
  .rejected 9 10 0,
  .rejected 4 7 2,
  .rejected 7 8 0,
  .rejected 8 9 0,
  .rejected 5 7 0,
  .rejected 8 10 1,
  .rejected 8 9 0,
  .rejected 0 1 0,
  .rejected 8 9 0,
  .rejected 0 2 0,
  .rejected 4 5 0,
  .rejected 8 10 0,
  .rejected 9 10 0,
  .rejected 8 9 0,
  .accepted 119 10 9 11 0,
  .rejected 4 13 5,
  .rejected 6 7 0,
  .rejected 0 14 1,
  .rejected 8 10 0,
  .rejected 0 2 0,
  .rejected 0 2 1]

private theorem row50Part32Valid : gapChunkValid 50 32 row50Part32 = true := by
  decide +kernel

private def row50Part64 : List GapCertificate := [
  .rejected 8 10 1,
  .rejected 9 10 0,
  .rejected 7 8 0,
  .rejected 7 9 0,
  .rejected 2 3 0,
  .rejected 4 6 1,
  .rejected 7 9 0,
  .rejected 3 4 0,
  .rejected 5 6 0,
  .rejected 3 6 2,
  .accepted 54 5 8 9 0,
  .rejected 0 1 0,
  .rejected 9 10 0,
  .rejected 9 11 1,
  .rejected 7 9 0,
  .rejected 0 1 0,
  .accepted 12 1 0 10 9,
  .rejected 9 10 0,
  .rejected 6 7 0,
  .rejected 0 1 0,
  .rejected 1 2 0,
  .rejected 7 8 0,
  .rejected 9 10 0,
  .rejected 9 10 0,
  .rejected 6 8 1,
  .rejected 8 10 1,
  .rejected 7 9 0,
  .rejected 0 1 0,
  .rejected 2 3 0,
  .rejected 2 4 0,
  .rejected 0 2 0,
  .rejected 7 8 0]

private theorem row50Part64Valid : gapChunkValid 50 64 row50Part64 = true := by
  decide +kernel

private def row50Part96 : List GapCertificate := [
  .rejected 0 1 0,
  .rejected 9 10 0,
  .rejected 6 8 0,
  .rejected 6 7 0,
  .rejected 0 1 0,
  .rejected 7 8 0,
  .rejected 9 10 0,
  .rejected 3 8 2,
  .rejected 0 2 0,
  .rejected 4 6 0,
  .rejected 4 5 0,
  .rejected 0 1 0,
  .rejected 6 8 1,
  .rejected 9 10 0,
  .rejected 4 6 0,
  .rejected 0 1 0,
  .rejected 8 9 0,
  .rejected 7 8 0,
  .rejected 0 1 0,
  .rejected 5 6 0,
  .rejected 8 9 0,
  .rejected 0 1 0,
  .rejected 6 7 0,
  .rejected 0 1 0,
  .rejected 7 9 1,
  .rejected 9 11 0,
  .rejected 9 10 0,
  .rejected 7 9 1,
  .rejected 7 8 0,
  .rejected 0 1 0,
  .rejected 7 8 0,
  .rejected 7 9 0]

private theorem row50Part96Valid : gapChunkValid 50 96 row50Part96 = true := by
  decide +kernel

private def row50Part128 : List GapCertificate := [
  .rejected 9 10 0,
  .rejected 9 11 1,
  .rejected 7 9 0,
  .rejected 0 1 0,
  .rejected 6 7 0,
  .rejected 0 1 0,
  .rejected 8 9 0,
  .rejected 5 6 0,
  .rejected 0 1 0,
  .rejected 7 8 0,
  .rejected 8 9 0,
  .rejected 0 1 0,
  .rejected 4 6 1,
  .rejected 9 10 0,
  .rejected 6 8 0,
  .rejected 0 1 0,
  .rejected 4 5 0,
  .rejected 4 6 1,
  .rejected 0 2 0,
  .rejected 3 8 3,
  .rejected 9 10 0,
  .rejected 7 8 0,
  .rejected 0 1 0,
  .rejected 6 7 0,
  .rejected 6 8 1,
  .rejected 9 10 0,
  .rejected 0 1 0,
  .rejected 7 8 0,
  .rejected 0 2 0,
  .rejected 2 4 1,
  .rejected 2 3 0,
  .rejected 0 1 0]

private theorem row50Part128Valid : gapChunkValid 50 128 row50Part128 = true := by
  decide +kernel

private def row50Part160 : List GapCertificate := [
  .rejected 7 9 1,
  .rejected 8 10 0,
  .rejected 6 8 0,
  .rejected 9 10 0,
  .rejected 9 10 0,
  .rejected 7 8 0,
  .rejected 1 2 0,
  .rejected 0 1 0,
  .rejected 6 7 0,
  .rejected 9 10 0,
  .accepted 12 1 0 10 6,
  .rejected 0 1 0,
  .rejected 7 9 0,
  .rejected 9 11 0,
  .rejected 9 10 0,
  .rejected 0 1 0,
  .accepted 54 5 8 9 0,
  .rejected 3 6 1,
  .rejected 5 6 0,
  .rejected 3 4 0,
  .rejected 7 9 1,
  .rejected 4 6 0,
  .rejected 2 3 0,
  .rejected 7 9 1,
  .rejected 7 8 0,
  .rejected 9 10 0,
  .rejected 8 10 0,
  .rejected 0 2 0,
  .rejected 0 2 1,
  .rejected 8 10 1,
  .rejected 0 14 6,
  .rejected 6 7 0]

private theorem row50Part160Valid : gapChunkValid 50 160 row50Part160 = true := by
  decide +kernel

private def row50Part192 : List GapCertificate := [
  .rejected 4 13 4,
  .accepted 119 10 9 11 1,
  .rejected 8 9 0,
  .rejected 9 10 0,
  .rejected 8 10 1,
  .rejected 4 5 0,
  .rejected 0 2 0,
  .rejected 8 9 0,
  .rejected 0 1 0,
  .rejected 8 9 0,
  .rejected 8 10 0,
  .rejected 5 7 0,
  .rejected 8 9 0,
  .rejected 7 8 0,
  .rejected 4 7 1,
  .rejected 9 10 0,
  .rejected 4 5 0,
  .rejected 9 10 0,
  .rejected 6 8 0,
  .rejected 5 6 0,
  .rejected 4 5 0,
  .rejected 4 6 0,
  .rejected 2 3 0,
  .rejected 1 2 0,
  .rejected 8 9 0,
  .rejected 2 3 0,
  .rejected 5 7 0,
  .rejected 0 2 0,
  .rejected 8 10 1,
  .rejected 5 6 0,
  .rejected 5 6 0,
  .rejected 8 9 0]

private theorem row50Part192Valid : gapChunkValid 50 192 row50Part192 = true := by
  decide +kernel

private def row50Part224 : List GapCertificate := [
  .rejected 7 8 0,
  .rejected 0 2 0,
  .rejected 7 8 0,
  .rejected 2 3 0,
  .rejected 1 2 0,
  .rejected 0 2 0,
  .rejected 9 11 0,
  .accepted 12 1 8 9 0,
  .rejected 9 11 1,
  .rejected 9 11 0,
  .rejected 8 10 0,
  .rejected 9 11 1,
  .rejected 9 10 0,
  .rejected 7 8 0,
  .rejected 5 6 0,
  .rejected 3 4 0,
  .rejected 8 10 1,
  .accepted 518 45 0 18 10,
  .accepted 58 5 9 11 0,
  .accepted 164 15 3 15 1,
  .accepted 82 7 1 15 1,
  .accepted 12 1 6 8 0,
  .accepted 11 1 9 11 0,
  .rejected 9 10 0,
  .rejected 6 7 0,
  .rejected 1 2 0]

private theorem row50Part224Valid : gapChunkValid 50 224 row50Part224 = true := by
  decide +kernel

def ramseyGapRow50 : List GapCertificate :=
  row50Part0 ++ row50Part32 ++ row50Part64 ++ row50Part96 ++ row50Part128 ++ row50Part160 ++ row50Part192 ++ row50Part224

theorem ramseyGapRow50Valid : gapRowValid 50 ramseyGapRow50 = true := by
  unfold ramseyGapRow50
  try simp only [List.append_assoc]
  apply gapRow_of_chunk rfl
  refine gapChunk_append row50Part0Valid ?_
  refine gapChunk_append row50Part32Valid ?_
  refine gapChunk_append row50Part64Valid ?_
  refine gapChunk_append row50Part96Valid ?_
  refine gapChunk_append row50Part128Valid ?_
  refine gapChunk_append row50Part160Valid ?_
  refine gapChunk_append row50Part192Valid ?_
  exact row50Part224Valid
