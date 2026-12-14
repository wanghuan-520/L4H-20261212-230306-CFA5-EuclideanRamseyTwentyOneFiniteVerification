import RamseyGapCheck

private def row57Part0 : List GapCertificate := [
  .rejected 0 1 0,
  .rejected 0 1 0,
  .rejected 5 6 0,
  .rejected 8 9 0,
  .rejected 9 11 0,
  .accepted 11 1 0 3 1,
  .accepted 27 2 9 11 1,
  .accepted 89 7 1 15 6,
  .accepted 62 5 3 15 5,
  .accepted 69 5 9 11 1,
  .accepted 35 3 0 18 17,
  .accepted 1157 85 1 18 16,
  .rejected 9 10 0,
  .rejected 6 7 0,
  .rejected 4 6 1,
  .rejected 0 1 0,
  .rejected 9 10 0,
  .rejected 9 11 0,
  .rejected 8 10 1,
  .rejected 0 1 0,
  .rejected 9 11 1,
  .rejected 9 10 0,
  .accepted 69 5 9 11 0,
  .rejected 9 11 0,
  .rejected 0 2 1,
  .rejected 1 2 0,
  .rejected 0 1 0,
  .rejected 4 5 0,
  .rejected 1 3 1,
  .rejected 7 9 0,
  .rejected 0 1 0,
  .rejected 8 9 0]

private theorem row57Part0Valid : gapChunkValid 57 0 row57Part0 = true := by
  decide +kernel

private def row57Part32 : List GapCertificate := [
  .rejected 5 6 0,
  .rejected 5 6 0,
  .rejected 5 7 0,
  .rejected 4 6 0,
  .rejected 0 2 1,
  .rejected 9 11 0,
  .rejected 0 1 0,
  .rejected 8 9 0,
  .rejected 3 4 0,
  .rejected 0 1 0,
  .rejected 9 10 0,
  .rejected 7 8 0,
  .rejected 0 1 0,
  .rejected 0 1 0,
  .rejected 6 8 1,
  .rejected 6 7 0,
  .rejected 4 5 0,
  .rejected 9 10 0,
  .rejected 2 5 2,
  .rejected 7 8 0,
  .rejected 0 1 0,
  .rejected 7 9 0,
  .rejected 8 9 0,
  .rejected 8 10 1,
  .rejected 8 9 0,
  .rejected 0 1 0,
  .rejected 8 9 0,
  .rejected 6 8 0,
  .rejected 0 1 0,
  .rejected 8 10 1,
  .rejected 9 10 0,
  .rejected 3 4 0]

private theorem row57Part32Valid : gapChunkValid 57 32 row57Part32 = true := by
  decide +kernel

private def row57Part64 : List GapCertificate := [
  .rejected 8 9 0,
  .accepted 27 2 9 11 0,
  .rejected 2 9 2,
  .accepted 68 5 5 7 0,
  .rejected 2 3 0,
  .rejected 9 11 0,
  .rejected 6 8 1,
  .rejected 0 2 0,
  .rejected 4 6 1,
  .rejected 8 10 1,
  .rejected 9 10 0,
  .rejected 0 1 0,
  .rejected 0 1 0,
  .rejected 6 7 0,
  .rejected 0 1 0,
  .rejected 4 6 1,
  .rejected 7 9 0,
  .rejected 3 4 0,
  .rejected 5 6 0,
  .rejected 8 9 0,
  .accepted 90 7 1 15 8,
  .rejected 7 8 0,
  .rejected 5 6 0,
  .rejected 9 10 0,
  .rejected 9 11 1,
  .rejected 7 9 0,
  .rejected 0 1 0,
  .accepted 64 5 1 13 7,
  .accepted 62 5 0 10 9,
  .rejected 9 10 0,
  .rejected 3 4 0,
  .rejected 0 1 0]

private theorem row57Part64Valid : gapChunkValid 57 64 row57Part64 = true := by
  decide +kernel

private def row57Part96 : List GapCertificate := [
  .rejected 4 5 0,
  .rejected 6 7 0,
  .rejected 9 10 0,
  .rejected 9 10 0,
  .rejected 5 8 1,
  .rejected 8 10 1,
  .rejected 7 9 0,
  .rejected 9 10 0,
  .rejected 5 6 0,
  .rejected 0 1 0,
  .rejected 5 7 1,
  .rejected 0 2 0,
  .rejected 4 6 0,
  .rejected 3 4 0,
  .rejected 0 1 0,
  .rejected 9 10 0,
  .rejected 6 8 0,
  .rejected 6 7 0,
  .rejected 0 1 0,
  .rejected 4 5 0,
  .rejected 9 10 0,
  .accepted 67 5 3 9 2,
  .rejected 5 7 1,
  .rejected 0 2 1,
  .rejected 0 1 0,
  .rejected 4 5 0,
  .rejected 0 1 0,
  .rejected 5 6 0,
  .rejected 9 10 0,
  .rejected 5 7 0,
  .rejected 9 10 0,
  .rejected 3 4 0]

private theorem row57Part96Valid : gapChunkValid 57 96 row57Part96 = true := by
  decide +kernel

private def row57Part128 : List GapCertificate := [
  .rejected 7 8 0,
  .rejected 7 8 0,
  .rejected 0 1 0,
  .rejected 5 6 0,
  .rejected 7 8 0,
  .rejected 0 1 0,
  .rejected 7 9 1,
  .rejected 0 1 0,
  .rejected 2 3 0,
  .rejected 2 5 1,
  .rejected 9 11 0,
  .rejected 9 11 1,
  .rejected 8 10 0,
  .rejected 9 10 0,
  .rejected 1 2 0,
  .rejected 1 2 0,
  .rejected 9 10 0,
  .rejected 8 10 1,
  .rejected 9 11 0,
  .rejected 9 11 1,
  .rejected 2 5 2,
  .rejected 2 3 0,
  .rejected 0 1 0,
  .rejected 7 9 0,
  .rejected 0 1 0,
  .rejected 7 8 0,
  .rejected 5 6 0,
  .rejected 0 1 0,
  .rejected 7 8 0,
  .rejected 7 8 0,
  .rejected 3 4 0,
  .rejected 9 10 0]

private theorem row57Part128Valid : gapChunkValid 57 128 row57Part128 = true := by
  decide +kernel

private def row57Part160 : List GapCertificate := [
  .rejected 5 7 1,
  .rejected 9 10 0,
  .rejected 5 6 0,
  .rejected 0 1 0,
  .rejected 4 5 0,
  .rejected 0 1 0,
  .rejected 0 2 0,
  .rejected 5 7 0,
  .accepted 67 5 3 9 1,
  .rejected 9 10 0,
  .rejected 4 5 0,
  .rejected 0 1 0,
  .rejected 6 7 0,
  .rejected 6 8 1,
  .rejected 9 10 0,
  .rejected 0 1 0,
  .rejected 3 4 0,
  .rejected 4 6 1,
  .rejected 0 2 0,
  .rejected 5 7 0,
  .rejected 0 1 0,
  .rejected 5 6 0,
  .rejected 9 10 0,
  .rejected 7 9 1,
  .rejected 8 10 0,
  .rejected 5 8 2,
  .rejected 9 10 0,
  .rejected 9 10 0,
  .rejected 6 7 0,
  .rejected 4 5 0,
  .rejected 0 1 0,
  .rejected 3 4 0]

private theorem row57Part160Valid : gapChunkValid 57 160 row57Part160 = true := by
  decide +kernel

private def row57Part192 : List GapCertificate := [
  .rejected 9 10 0,
  .accepted 62 5 0 10 6,
  .accepted 64 5 1 13 11,
  .rejected 0 1 0,
  .rejected 7 9 0,
  .rejected 9 11 0,
  .rejected 9 10 0,
  .rejected 5 6 0,
  .rejected 7 8 0,
  .accepted 90 7 1 15 13,
  .rejected 8 9 0,
  .rejected 5 6 0,
  .rejected 3 4 0,
  .rejected 7 9 1,
  .rejected 4 6 0,
  .rejected 0 1 0,
  .rejected 6 7 0,
  .rejected 0 1 0,
  .rejected 0 1 0,
  .rejected 9 10 0,
  .rejected 8 10 0,
  .rejected 4 6 0,
  .rejected 0 2 0,
  .rejected 6 8 0,
  .rejected 9 11 1,
  .rejected 2 3 0,
  .accepted 68 5 5 7 1,
  .rejected 2 9 5,
  .accepted 27 2 9 11 1,
  .rejected 8 9 0,
  .rejected 3 4 0,
  .rejected 9 10 0]

private theorem row57Part192Valid : gapChunkValid 57 192 row57Part192 = true := by
  decide +kernel

private def row57Part224 : List GapCertificate := [
  .rejected 8 10 0,
  .rejected 0 1 0,
  .rejected 6 8 0,
  .rejected 8 9 0,
  .rejected 0 1 0,
  .rejected 8 9 0,
  .rejected 8 10 0,
  .rejected 8 9 0,
  .rejected 7 9 1,
  .rejected 0 1 0,
  .rejected 7 8 0,
  .rejected 2 5 1,
  .rejected 9 10 0,
  .rejected 4 5 0,
  .rejected 6 7 0,
  .rejected 6 8 0,
  .rejected 0 1 0,
  .rejected 0 1 0,
  .rejected 7 8 0,
  .rejected 9 10 0,
  .rejected 0 1 0,
  .rejected 3 4 0,
  .rejected 8 9 0,
  .rejected 0 1 0,
  .rejected 9 11 1,
  .rejected 0 2 0,
  .rejected 4 6 0,
  .rejected 5 7 1,
  .rejected 5 6 0,
  .rejected 5 6 0,
  .rejected 8 9 0,
  .rejected 0 1 0]

private theorem row57Part224Valid : gapChunkValid 57 224 row57Part224 = true := by
  decide +kernel

private def row57Part256 : List GapCertificate := [
  .rejected 7 9 1,
  .rejected 1 3 0,
  .rejected 4 5 0,
  .rejected 0 1 0,
  .rejected 1 2 0,
  .rejected 0 2 0,
  .rejected 9 11 0,
  .accepted 69 5 9 11 1,
  .rejected 9 10 0,
  .rejected 9 11 0,
  .rejected 0 1 0,
  .rejected 8 10 0,
  .rejected 9 11 1,
  .rejected 9 10 0,
  .rejected 0 1 0,
  .rejected 4 6 0,
  .rejected 6 7 0,
  .rejected 9 10 0,
  .accepted 1157 85 1 18 1,
  .accepted 35 3 0 18 10,
  .accepted 69 5 9 11 0,
  .accepted 62 5 3 15 1,
  .accepted 89 7 1 15 1,
  .accepted 27 2 9 11 0,
  .accepted 11 1 0 3 2,
  .rejected 9 11 1,
  .rejected 8 9 0,
  .rejected 5 6 0,
  .rejected 0 1 0]

private theorem row57Part256Valid : gapChunkValid 57 256 row57Part256 = true := by
  decide +kernel

def ramseyGapRow57 : List GapCertificate :=
  row57Part0 ++ row57Part32 ++ row57Part64 ++ row57Part96 ++ row57Part128 ++ row57Part160 ++ row57Part192 ++ row57Part224 ++ row57Part256

theorem ramseyGapRow57Valid : gapRowValid 57 ramseyGapRow57 = true := by
  unfold ramseyGapRow57
  try simp only [List.append_assoc]
  apply gapRow_of_chunk (by simp only [List.length_append]; decide +kernel)
  refine gapChunk_append row57Part0Valid ?_
  refine gapChunk_append row57Part32Valid ?_
  refine gapChunk_append row57Part64Valid ?_
  refine gapChunk_append row57Part96Valid ?_
  refine gapChunk_append row57Part128Valid ?_
  refine gapChunk_append row57Part160Valid ?_
  refine gapChunk_append row57Part192Valid ?_
  refine gapChunk_append row57Part224Valid ?_
  exact row57Part256Valid
