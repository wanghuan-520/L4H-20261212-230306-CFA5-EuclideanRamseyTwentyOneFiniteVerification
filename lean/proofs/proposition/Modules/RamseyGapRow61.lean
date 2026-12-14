import RamseyGapCheck

private def row61Part0 : List GapCertificate := [
  .rejected 0 1 0,
  .rejected 0 1 0,
  .rejected 5 6 0,
  .rejected 8 9 0,
  .rejected 9 10 0,
  .accepted 13 1 9 11 1,
  .accepted 72 5 6 8 1,
  .accepted 14 1 6 8 1,
  .accepted 257 20 1 5 3,
  .accepted 73 5 9 11 1,
  .accepted 13 1 9 11 1,
  .accepted 637 45 0 18 17,
  .rejected 8 10 0,
  .rejected 9 10 0,
  .rejected 6 7 0,
  .rejected 4 6 1,
  .rejected 0 1 0,
  .rejected 9 10 0,
  .rejected 9 11 0,
  .rejected 7 9 1,
  .rejected 8 10 1,
  .rejected 9 11 1,
  .rejected 9 11 0,
  .accepted 15 1 9 10 0,
  .rejected 9 11 0,
  .rejected 3 5 1,
  .rejected 4 6 0,
  .rejected 5 6 0,
  .rejected 2 3 0,
  .rejected 0 1 0,
  .rejected 1 3 1,
  .rejected 7 9 0]

private theorem row61Part0Valid : gapChunkValid 61 0 row61Part0 = true := by
  decide +kernel

private def row61Part32 : List GapCertificate := [
  .rejected 7 8 0,
  .rejected 8 9 0,
  .rejected 0 1 0,
  .rejected 8 9 0,
  .rejected 3 9 1,
  .rejected 8 10 0,
  .rejected 0 2 0,
  .rejected 5 7 1,
  .rejected 2 3 0,
  .rejected 3 4 0,
  .rejected 8 9 0,
  .rejected 3 4 0,
  .rejected 4 5 0,
  .rejected 7 9 1,
  .rejected 7 8 0,
  .rejected 0 1 0,
  .rejected 5 6 0,
  .rejected 6 8 1,
  .rejected 9 10 0,
  .rejected 0 1 0,
  .rejected 9 11 1,
  .rejected 9 10 0,
  .rejected 4 6 0,
  .rejected 7 8 0,
  .rejected 8 9 0,
  .rejected 7 9 0,
  .rejected 0 1 0,
  .rejected 0 3 2,
  .rejected 8 9 0,
  .rejected 0 1 0,
  .rejected 8 9 0,
  .rejected 0 3 2]

private theorem row61Part32Valid : gapChunkValid 61 32 row61Part32 = true := by
  decide +kernel

private def row61Part64 : List GapCertificate := [
  .rejected 3 5 0,
  .rejected 9 11 1,
  .rejected 8 10 0,
  .rejected 9 10 0,
  .rejected 0 1 0,
  .rejected 9 10 0,
  .accepted 100 7 3 10 2,
  .rejected 2 12 6,
  .rejected 6 7 0,
  .rejected 7 9 1,
  .rejected 9 11 0,
  .rejected 6 8 1,
  .rejected 0 2 0,
  .rejected 2 4 0,
  .rejected 8 10 1,
  .rejected 7 9 0,
  .rejected 3 4 0,
  .rejected 7 8 0,
  .rejected 7 8 0,
  .rejected 0 1 0,
  .rejected 8 9 0,
  .rejected 4 6 0,
  .rejected 6 8 0,
  .rejected 0 1 0,
  .rejected 8 9 0,
  .rejected 3 6 2,
  .accepted 93 7 1 15 8,
  .rejected 7 8 0,
  .rejected 5 6 0,
  .rejected 9 10 0,
  .rejected 9 11 1,
  .rejected 9 11 0]

private theorem row61Part64Valid : gapChunkValid 61 64 row61Part64 = true := by
  decide +kernel

private def row61Part96 : List GapCertificate := [
  .rejected 8 9 0,
  .rejected 9 11 0,
  .accepted 14 1 1 11 9,
  .rejected 9 10 0,
  .rejected 8 9 0,
  .rejected 0 1 0,
  .rejected 0 1 0,
  .rejected 4 5 0,
  .rejected 8 10 1,
  .rejected 9 10 0,
  .rejected 9 10 0,
  .rejected 5 8 1,
  .rejected 8 10 1,
  .rejected 7 9 0,
  .rejected 6 8 0,
  .rejected 0 1 0,
  .rejected 4 5 0,
  .rejected 6 8 1,
  .rejected 0 2 0,
  .rejected 1 3 1,
  .rejected 7 8 0,
  .rejected 2 3 0,
  .rejected 6 7 0,
  .rejected 9 10 0,
  .rejected 6 8 0,
  .rejected 5 6 0,
  .rejected 0 1 0,
  .rejected 4 5 0,
  .rejected 9 10 0,
  .accepted 15 1 8 9 0,
  .rejected 7 11 3,
  .rejected 0 2 0]

private theorem row61Part96Valid : gapChunkValid 61 96 row61Part96 = true := by
  decide +kernel

private def row61Part128 : List GapCertificate := [
  .rejected 4 6 0,
  .rejected 5 6 0,
  .rejected 7 8 0,
  .rejected 0 1 0,
  .rejected 5 7 1,
  .rejected 9 10 0,
  .rejected 5 7 0,
  .rejected 3 4 0,
  .rejected 3 4 0,
  .rejected 7 8 0,
  .rejected 7 8 0,
  .rejected 0 1 0,
  .rejected 2 4 0,
  .rejected 0 1 0,
  .rejected 3 4 0,
  .rejected 6 7 0,
  .rejected 6 7 0,
  .rejected 4 5 0,
  .rejected 3 9 4,
  .accepted 73 5 2 12 1,
  .rejected 9 11 0,
  .rejected 9 10 0,
  .rejected 7 9 1,
  .rejected 9 10 0,
  .rejected 1 2 0,
  .rejected 1 2 0,
  .rejected 9 10 0,
  .rejected 7 9 0,
  .rejected 9 10 0,
  .rejected 9 11 1,
  .accepted 73 5 2 12 4,
  .rejected 3 9 5]

private theorem row61Part128Valid : gapChunkValid 61 128 row61Part128 = true := by
  decide +kernel

private def row61Part160 : List GapCertificate := [
  .rejected 4 5 0,
  .rejected 6 7 0,
  .rejected 6 7 0,
  .rejected 3 4 0,
  .rejected 0 1 0,
  .rejected 2 4 0,
  .rejected 0 1 0,
  .rejected 7 8 0,
  .rejected 7 8 0,
  .rejected 3 4 0,
  .rejected 3 4 0,
  .rejected 5 7 1,
  .rejected 9 10 0,
  .rejected 5 7 0,
  .rejected 0 1 0,
  .rejected 7 8 0,
  .rejected 5 6 0,
  .rejected 4 6 1,
  .rejected 0 2 0,
  .rejected 7 11 3,
  .accepted 15 1 8 9 0,
  .rejected 9 10 0,
  .rejected 4 5 0,
  .rejected 0 1 0,
  .rejected 5 6 0,
  .rejected 6 8 1,
  .rejected 9 10 0,
  .rejected 6 7 0,
  .rejected 2 3 0,
  .rejected 7 8 0,
  .rejected 1 3 0,
  .rejected 0 2 0]

private theorem row61Part160Valid : gapChunkValid 61 160 row61Part160 = true := by
  decide +kernel

private def row61Part192 : List GapCertificate := [
  .rejected 6 8 0,
  .rejected 4 5 0,
  .rejected 0 1 0,
  .rejected 6 8 1,
  .rejected 7 9 1,
  .rejected 8 10 0,
  .rejected 5 8 2,
  .rejected 9 10 0,
  .rejected 9 10 0,
  .rejected 8 10 0,
  .rejected 4 5 0,
  .rejected 0 1 0,
  .rejected 0 1 0,
  .rejected 8 9 0,
  .rejected 9 10 0,
  .accepted 14 1 1 11 6,
  .rejected 9 11 1,
  .rejected 8 9 0,
  .rejected 9 11 0,
  .rejected 9 11 0,
  .rejected 9 10 0,
  .rejected 5 6 0,
  .rejected 7 8 0,
  .accepted 93 7 1 15 13,
  .rejected 3 6 1,
  .rejected 8 9 0,
  .rejected 0 1 0,
  .rejected 6 8 1,
  .rejected 4 6 1,
  .rejected 8 9 0,
  .rejected 0 1 0,
  .rejected 7 8 0]

private theorem row61Part192Valid : gapChunkValid 61 192 row61Part192 = true := by
  decide +kernel

private def row61Part224 : List GapCertificate := [
  .rejected 7 8 0,
  .rejected 3 4 0,
  .rejected 7 9 1,
  .rejected 8 10 0,
  .rejected 2 4 1,
  .rejected 0 2 0,
  .rejected 6 8 0,
  .rejected 9 11 1,
  .rejected 7 9 0,
  .rejected 6 7 0,
  .rejected 2 12 9,
  .accepted 100 7 3 10 5,
  .rejected 9 10 0,
  .rejected 0 1 0,
  .rejected 9 10 0,
  .rejected 8 10 1,
  .rejected 9 11 0,
  .rejected 3 5 1,
  .rejected 0 3 1,
  .rejected 8 9 0,
  .rejected 0 1 0,
  .rejected 8 9 0,
  .rejected 0 3 1,
  .rejected 0 1 0,
  .rejected 7 9 0,
  .rejected 8 9 0,
  .rejected 7 8 0,
  .rejected 4 6 1,
  .rejected 9 10 0,
  .rejected 9 11 0,
  .rejected 0 1 0,
  .rejected 9 10 0]

private theorem row61Part224Valid : gapChunkValid 61 224 row61Part224 = true := by
  decide +kernel

private def row61Part256 : List GapCertificate := [
  .rejected 6 8 0,
  .rejected 5 6 0,
  .rejected 0 1 0,
  .rejected 7 8 0,
  .rejected 7 9 0,
  .rejected 4 5 0,
  .rejected 3 4 0,
  .rejected 8 9 0,
  .rejected 3 4 0,
  .rejected 2 3 0,
  .rejected 5 7 0,
  .rejected 0 2 0,
  .rejected 8 10 0,
  .rejected 3 9 2,
  .rejected 8 9 0,
  .rejected 0 1 0,
  .rejected 8 9 0,
  .rejected 7 8 0,
  .rejected 7 9 1,
  .rejected 1 3 0,
  .rejected 0 1 0,
  .rejected 2 3 0,
  .rejected 5 6 0,
  .rejected 4 6 1,
  .rejected 3 5 0,
  .rejected 9 11 0,
  .accepted 15 1 9 10 0,
  .rejected 9 11 1,
  .rejected 9 11 0,
  .rejected 8 10 0,
  .rejected 7 9 0,
  .rejected 9 11 1]

private theorem row61Part256Valid : gapChunkValid 61 256 row61Part256 = true := by
  decide +kernel

private def row61Part288 : List GapCertificate := [
  .rejected 9 10 0,
  .rejected 0 1 0,
  .rejected 4 6 0,
  .rejected 6 7 0,
  .rejected 9 10 0,
  .rejected 8 10 1,
  .accepted 637 45 0 18 10,
  .accepted 13 1 9 11 0,
  .accepted 73 5 9 11 0,
  .accepted 257 20 1 5 3,
  .accepted 14 1 6 8 0,
  .accepted 72 5 6 8 0,
  .accepted 13 1 9 11 0,
  .rejected 9 10 0,
  .rejected 8 9 0,
  .rejected 5 6 0,
  .rejected 0 1 0]

private theorem row61Part288Valid : gapChunkValid 61 288 row61Part288 = true := by
  decide +kernel

def ramseyGapRow61 : List GapCertificate :=
  row61Part0 ++ row61Part32 ++ row61Part64 ++ row61Part96 ++ row61Part128 ++ row61Part160 ++ row61Part192 ++ row61Part224 ++ row61Part256 ++ row61Part288

theorem ramseyGapRow61Valid : gapRowValid 61 ramseyGapRow61 = true := by
  unfold ramseyGapRow61
  try simp only [List.append_assoc]
  apply gapRow_of_chunk (by simp only [List.length_append]; decide +kernel)
  refine gapChunk_append row61Part0Valid ?_
  refine gapChunk_append row61Part32Valid ?_
  refine gapChunk_append row61Part64Valid ?_
  refine gapChunk_append row61Part96Valid ?_
  refine gapChunk_append row61Part128Valid ?_
  refine gapChunk_append row61Part160Valid ?_
  refine gapChunk_append row61Part192Valid ?_
  refine gapChunk_append row61Part224Valid ?_
  refine gapChunk_append row61Part256Valid ?_
  exact row61Part288Valid
