import RamseyGapCheck

private def row45Part0 : List GapCertificate := [
  .rejected 0 1 0,
  .rejected 2 3 0,
  .rejected 7 8 0,
  .rejected 9 10 0,
  .accepted 17 2 5 7 1,
  .accepted 10 1 0 3 1,
  .accepted 48 5 7 9 1,
  .rejected 9 11 1,
  .accepted 49 5 0 18 17,
  .rejected 8 10 0,
  .rejected 3 4 0,
  .rejected 4 6 1,
  .rejected 6 7 0,
  .rejected 9 10 0,
  .rejected 7 9 1,
  .rejected 0 1 0,
  .rejected 9 11 1,
  .accepted 11 1 9 10 0,
  .rejected 9 11 0,
  .rejected 4 6 0,
  .rejected 5 6 0,
  .rejected 6 7 0,
  .rejected 6 8 0,
  .rejected 7 9 0,
  .rejected 4 5 0,
  .rejected 0 1 0,
  .rejected 5 6 0,
  .rejected 8 10 0,
  .rejected 0 2 0,
  .rejected 2 4 1,
  .rejected 0 1 0,
  .rejected 8 9 0]

private theorem row45Part0Valid : gapChunkValid 45 0 row45Part0 = true := by
  decide +kernel

private def row45Part32 : List GapCertificate := [
  .rejected 0 1 0,
  .rejected 9 10 0,
  .rejected 7 8 0,
  .rejected 3 4 0,
  .rejected 6 8 1,
  .rejected 9 10 0,
  .rejected 4 5 0,
  .rejected 9 10 0,
  .rejected 0 2 0,
  .rejected 0 1 0,
  .rejected 7 9 0,
  .rejected 2 3 0,
  .rejected 8 9 0,
  .rejected 0 1 0,
  .rejected 8 9 0,
  .rejected 1 3 1,
  .rejected 9 11 1,
  .rejected 9 10 0,
  .rejected 0 1 0,
  .rejected 9 11 0,
  .accepted 384 35 2 9 2,
  .accepted 54 5 6 7 0,
  .accepted 153 14 0 14 1,
  .rejected 8 10 0,
  .rejected 0 2 0,
  .rejected 4 6 1,
  .rejected 7 9 0,
  .rejected 3 4 0,
  .rejected 0 1 0,
  .rejected 6 7 0,
  .rejected 8 9 0,
  .rejected 7 9 0]

private theorem row45Part32Valid : gapChunkValid 45 32 row45Part32 = true := by
  decide +kernel

private def row45Part64 : List GapCertificate := [
  .rejected 3 4 0,
  .rejected 8 9 0,
  .rejected 2 13 6,
  .rejected 8 9 0,
  .rejected 5 6 0,
  .rejected 4 6 1,
  .rejected 9 11 0,
  .rejected 0 1 0,
  .accepted 54 5 0 10 9,
  .rejected 9 10 0,
  .rejected 6 7 0,
  .rejected 0 1 0,
  .rejected 4 5 0,
  .rejected 7 9 1,
  .rejected 9 10 0,
  .rejected 5 8 1,
  .rejected 8 10 1,
  .rejected 7 9 0,
  .rejected 3 4 0,
  .rejected 8 9 0,
  .rejected 0 2 1,
  .rejected 0 2 1,
  .rejected 3 4 0,
  .rejected 6 7 0,
  .rejected 9 10 0,
  .rejected 6 7 0,
  .rejected 0 1 0,
  .rejected 7 8 0,
  .rejected 8 9 0,
  .rejected 7 11 3,
  .rejected 0 2 1,
  .rejected 5 6 0]

private theorem row45Part64Valid : gapChunkValid 45 64 row45Part64 = true := by
  decide +kernel

private def row45Part96 : List GapCertificate := [
  .rejected 6 7 0,
  .rejected 3 4 0,
  .rejected 9 10 0,
  .rejected 4 6 0,
  .rejected 0 1 0,
  .rejected 7 8 0,
  .rejected 1 2 0,
  .rejected 0 2 0,
  .rejected 0 1 0,
  .rejected 0 1 0,
  .rejected 7 9 1,
  .rejected 4 5 0,
  .rejected 7 9 1,
  .rejected 9 11 0,
  .rejected 8 9 0,
  .rejected 9 10 0,
  .rejected 3 4 0,
  .rejected 3 4 0,
  .rejected 9 10 0,
  .rejected 8 9 0,
  .rejected 9 11 1,
  .rejected 7 9 0,
  .rejected 4 5 0,
  .rejected 7 9 0,
  .rejected 0 1 0,
  .rejected 0 1 0,
  .rejected 0 2 0,
  .rejected 1 2 0,
  .rejected 7 8 0,
  .rejected 0 1 0,
  .rejected 4 6 1,
  .rejected 9 10 0]

private theorem row45Part96Valid : gapChunkValid 45 96 row45Part96 = true := by
  decide +kernel

private def row45Part128 : List GapCertificate := [
  .rejected 3 4 0,
  .rejected 6 7 0,
  .rejected 5 6 0,
  .rejected 0 2 0,
  .rejected 7 11 3,
  .rejected 8 9 0,
  .rejected 7 8 0,
  .rejected 0 1 0,
  .rejected 6 7 0,
  .rejected 9 10 0,
  .rejected 6 7 0,
  .rejected 3 4 0,
  .rejected 0 2 0,
  .rejected 0 2 0,
  .rejected 8 9 0,
  .rejected 3 4 0,
  .rejected 7 9 1,
  .rejected 8 10 0,
  .rejected 5 8 2,
  .rejected 9 10 0,
  .rejected 7 9 0,
  .rejected 4 5 0,
  .rejected 0 1 0,
  .rejected 6 7 0,
  .rejected 9 10 0,
  .accepted 54 5 0 10 6,
  .rejected 0 1 0,
  .rejected 9 11 0,
  .rejected 4 6 0,
  .rejected 5 6 0,
  .rejected 8 9 0,
  .rejected 2 13 5]

private theorem row45Part128Valid : gapChunkValid 45 128 row45Part128 = true := by
  decide +kernel

private def row45Part160 : List GapCertificate := [
  .rejected 8 9 0,
  .rejected 3 4 0,
  .rejected 7 9 1,
  .rejected 8 9 0,
  .rejected 6 7 0,
  .rejected 0 1 0,
  .rejected 3 4 0,
  .rejected 7 9 0,
  .rejected 4 6 0,
  .rejected 0 2 0,
  .rejected 8 10 1,
  .accepted 153 14 0 14 6,
  .accepted 54 5 6 7 0,
  .accepted 384 35 2 9 5,
  .rejected 9 11 1,
  .rejected 0 1 0,
  .rejected 9 10 0,
  .rejected 9 11 0,
  .rejected 1 3 0,
  .rejected 8 9 0,
  .rejected 0 1 0,
  .rejected 8 9 0,
  .rejected 2 3 0,
  .rejected 7 9 0,
  .rejected 0 1 0,
  .rejected 0 2 1,
  .rejected 9 10 0,
  .rejected 4 5 0,
  .rejected 9 10 0,
  .rejected 6 8 0,
  .rejected 3 4 0,
  .rejected 7 8 0]

private theorem row45Part160Valid : gapChunkValid 45 160 row45Part160 = true := by
  decide +kernel

private def row45Part192 : List GapCertificate := [
  .rejected 9 10 0,
  .rejected 0 1 0,
  .rejected 8 9 0,
  .rejected 0 1 0,
  .rejected 2 4 0,
  .rejected 0 2 0,
  .rejected 8 10 1,
  .rejected 5 6 0,
  .rejected 0 1 0,
  .rejected 4 5 0,
  .rejected 7 9 1,
  .rejected 6 8 1,
  .rejected 6 7 0,
  .rejected 5 6 0,
  .rejected 4 6 1,
  .rejected 9 11 0,
  .accepted 11 1 9 10 0,
  .rejected 9 11 0,
  .rejected 0 1 0,
  .rejected 7 9 0,
  .rejected 9 10 0,
  .rejected 6 7 0,
  .rejected 4 6 0,
  .rejected 3 4 0,
  .rejected 8 10 1,
  .accepted 49 5 0 18 10,
  .rejected 9 11 0,
  .accepted 48 5 7 9 0,
  .accepted 10 1 0 3 2,
  .accepted 17 2 5 7 0,
  .rejected 9 10 0,
  .rejected 7 8 0]

private theorem row45Part192Valid : gapChunkValid 45 192 row45Part192 = true := by
  decide +kernel

private def row45Part224 : List GapCertificate := [
  .rejected 2 3 0]

private theorem row45Part224Valid : gapChunkValid 45 224 row45Part224 = true := by
  decide +kernel

def ramseyGapRow45 : List GapCertificate :=
  row45Part0 ++ row45Part32 ++ row45Part64 ++ row45Part96 ++ row45Part128 ++ row45Part160 ++ row45Part192 ++ row45Part224

theorem ramseyGapRow45Valid : gapRowValid 45 ramseyGapRow45 = true := by
  unfold ramseyGapRow45
  try simp only [List.append_assoc]
  apply gapRow_of_chunk rfl
  refine gapChunk_append row45Part0Valid ?_
  refine gapChunk_append row45Part32Valid ?_
  refine gapChunk_append row45Part64Valid ?_
  refine gapChunk_append row45Part96Valid ?_
  refine gapChunk_append row45Part128Valid ?_
  refine gapChunk_append row45Part160Valid ?_
  refine gapChunk_append row45Part192Valid ?_
  exact row45Part224Valid
