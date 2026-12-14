import RamseyGapCheck

private def row35Part0 : List GapCertificate := [
  .rejected 0 1 0,
  .rejected 4 5 0,
  .rejected 8 9 0,
  .accepted 7 1 5 7 1,
  .accepted 8 1 6 8 1,
  .accepted 15 2 9 11 0,
  .accepted 103 15 1 7 4,
  .rejected 8 10 0,
  .rejected 6 7 0,
  .rejected 7 8 0,
  .rejected 9 10 0,
  .rejected 0 2 0,
  .rejected 9 11 1,
  .rejected 9 10 0,
  .rejected 9 11 0,
  .rejected 4 6 0,
  .rejected 0 1 0,
  .rejected 7 8 0,
  .rejected 7 8 0,
  .rejected 7 8 0,
  .rejected 8 9 0,
  .rejected 4 6 0,
  .rejected 0 2 0,
  .rejected 2 3 0,
  .rejected 8 9 0,
  .rejected 0 1 0,
  .rejected 3 5 1,
  .rejected 0 1 0,
  .rejected 6 8 1,
  .rejected 3 4 0,
  .rejected 9 10 0,
  .rejected 3 5 0]

private theorem row35Part0Valid : gapChunkValid 35 0 row35Part0 = true := by
  decide +kernel

private def row35Part32 : List GapCertificate := [
  .rejected 0 1 0,
  .rejected 5 7 0,
  .rejected 6 7 0,
  .rejected 0 1 0,
  .rejected 4 5 0,
  .rejected 4 5 0,
  .rejected 9 10 0,
  .rejected 0 1 0,
  .accepted 8 1 0 5 1,
  .rejected 5 6 0,
  .rejected 7 9 1,
  .rejected 6 8 1,
  .rejected 9 10 0,
  .rejected 5 7 1,
  .rejected 3 4 0,
  .rejected 7 8 0,
  .rejected 0 1 0,
  .rejected 7 9 0,
  .rejected 0 1 0,
  .rejected 7 8 0,
  .rejected 8 9 0,
  .rejected 4 5 0,
  .rejected 8 10 0,
  .rejected 8 9 0,
  .rejected 8 10 1,
  .rejected 9 10 0,
  .rejected 0 1 0,
  .rejected 4 5 0,
  .rejected 9 10 0,
  .rejected 5 6 0,
  .rejected 8 10 1,
  .rejected 6 8 0]

private theorem row35Part32Valid : gapChunkValid 35 32 row35Part32 = true := by
  decide +kernel

private def row35Part64 : List GapCertificate := [
  .rejected 5 6 0,
  .rejected 6 8 1,
  .rejected 1 3 1,
  .rejected 3 4 0,
  .rejected 9 10 0,
  .rejected 4 5 0,
  .rejected 0 1 0,
  .rejected 9 10 0,
  .rejected 3 8 2,
  .rejected 0 2 0,
  .rejected 5 6 0,
  .rejected 0 1 0,
  .rejected 9 10 0,
  .rejected 4 6 0,
  .rejected 3 4 0,
  .rejected 8 9 0,
  .rejected 0 2 1,
  .rejected 0 1 0,
  .rejected 6 7 0,
  .rejected 3 4 0,
  .rejected 7 9 1,
  .rejected 9 11 0,
  .rejected 7 9 1,
  .rejected 5 6 0,
  .rejected 5 6 0,
  .rejected 7 9 0,
  .rejected 9 11 1,
  .rejected 7 9 0,
  .rejected 3 4 0,
  .rejected 6 7 0,
  .rejected 0 1 0,
  .rejected 0 2 0]

private theorem row35Part64Valid : gapChunkValid 35 64 row35Part64 = true := by
  decide +kernel

private def row35Part96 : List GapCertificate := [
  .rejected 8 9 0,
  .rejected 3 4 0,
  .rejected 4 6 1,
  .rejected 9 10 0,
  .rejected 0 1 0,
  .rejected 5 6 0,
  .rejected 0 2 0,
  .rejected 3 8 3,
  .rejected 9 10 0,
  .rejected 0 1 0,
  .rejected 4 5 0,
  .rejected 9 10 0,
  .rejected 3 4 0,
  .rejected 1 3 0,
  .rejected 6 8 0,
  .rejected 5 6 0,
  .rejected 6 8 1,
  .rejected 8 10 0,
  .rejected 5 6 0,
  .rejected 9 10 0,
  .rejected 4 5 0,
  .rejected 0 1 0,
  .rejected 9 10 0,
  .rejected 8 10 0,
  .rejected 8 9 0,
  .rejected 8 10 1,
  .rejected 4 5 0,
  .rejected 8 9 0,
  .rejected 7 8 0,
  .rejected 0 1 0,
  .rejected 7 9 1,
  .rejected 0 1 0]

private theorem row35Part96Valid : gapChunkValid 35 96 row35Part96 = true := by
  decide +kernel

private def row35Part128 : List GapCertificate := [
  .rejected 7 8 0,
  .rejected 3 4 0,
  .rejected 5 7 0,
  .rejected 9 10 0,
  .rejected 6 8 0,
  .rejected 7 9 0,
  .rejected 5 6 0,
  .accepted 8 1 0 5 2,
  .rejected 0 1 0,
  .rejected 9 10 0,
  .rejected 4 5 0,
  .rejected 4 5 0,
  .rejected 0 1 0,
  .rejected 6 7 0,
  .rejected 5 7 0,
  .rejected 0 1 0,
  .rejected 3 5 1,
  .rejected 9 10 0,
  .rejected 3 4 0,
  .rejected 6 8 0,
  .rejected 0 1 0,
  .rejected 3 5 0,
  .rejected 0 1 0,
  .rejected 8 9 0,
  .rejected 2 3 0,
  .rejected 0 2 0,
  .rejected 4 6 1,
  .rejected 8 9 0,
  .rejected 7 8 0,
  .rejected 7 8 0,
  .rejected 7 8 0,
  .rejected 0 1 0]

private theorem row35Part128Valid : gapChunkValid 35 128 row35Part128 = true := by
  decide +kernel

private def row35Part160 : List GapCertificate := [
  .rejected 4 6 1,
  .rejected 9 11 0,
  .rejected 9 10 0,
  .rejected 9 11 0,
  .rejected 0 2 1,
  .rejected 9 10 0,
  .rejected 7 8 0,
  .rejected 6 7 0,
  .rejected 8 10 1,
  .accepted 103 15 1 7 5,
  .accepted 15 2 9 11 1,
  .accepted 8 1 6 8 0,
  .accepted 7 1 5 7 0,
  .rejected 8 9 0,
  .rejected 4 5 0]

private theorem row35Part160Valid : gapChunkValid 35 160 row35Part160 = true := by
  decide +kernel

def ramseyGapRow35 : List GapCertificate :=
  row35Part0 ++ row35Part32 ++ row35Part64 ++ row35Part96 ++ row35Part128 ++ row35Part160

theorem ramseyGapRow35Valid : gapRowValid 35 ramseyGapRow35 = true := by
  unfold ramseyGapRow35
  try simp only [List.append_assoc]
  apply gapRow_of_chunk rfl
  refine gapChunk_append row35Part0Valid ?_
  refine gapChunk_append row35Part32Valid ?_
  refine gapChunk_append row35Part64Valid ?_
  refine gapChunk_append row35Part96Valid ?_
  refine gapChunk_append row35Part128Valid ?_
  exact row35Part160Valid
