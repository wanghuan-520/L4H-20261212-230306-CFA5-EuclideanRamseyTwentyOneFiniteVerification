import RamseyGapCheck

private def row65Part0 : List GapCertificate := [
  .rejected 0 1 0,
  .rejected 0 1 0,
  .rejected 4 5 0,
  .rejected 7 8 0,
  .rejected 9 10 0,
  .accepted 15 1 9 11 0,
  .accepted 183 14 0 14 5,
  .accepted 15 1 9 11 1,
  .accepted 101 7 1 15 6,
  .accepted 72 5 7 9 1,
  .rejected 9 11 1,
  .accepted 193 15 1 7 4,
  .accepted 73 5 8 9 0,
  .rejected 8 10 0,
  .rejected 9 10 0,
  .rejected 6 7 0,
  .rejected 4 6 1,
  .rejected 7 8 0,
  .rejected 9 10 0,
  .rejected 9 11 0,
  .rejected 9 11 0,
  .rejected 8 10 1,
  .rejected 9 11 1,
  .rejected 9 11 1,
  .rejected 9 10 0,
  .accepted 15 1 0 1 0,
  .rejected 9 11 0,
  .rejected 0 2 0,
  .rejected 0 3 2,
  .rejected 5 6 0,
  .rejected 6 7 0,
  .rejected 0 1 0]

private theorem row65Part0Valid : gapChunkValid 65 0 row65Part0 = true := by
  decide +kernel

private def row65Part32 : List GapCertificate := [
  .rejected 1 3 1,
  .rejected 7 9 0,
  .rejected 7 8 0,
  .rejected 8 9 0,
  .rejected 0 1 0,
  .rejected 8 9 0,
  .rejected 1 8 5,
  .rejected 8 10 0,
  .rejected 4 6 0,
  .rejected 0 2 1,
  .rejected 2 4 1,
  .rejected 2 3 0,
  .rejected 8 9 0,
  .rejected 4 6 1,
  .rejected 3 4 0,
  .rejected 4 5 0,
  .rejected 4 6 1,
  .rejected 7 8 0,
  .rejected 0 1 0,
  .rejected 5 6 0,
  .rejected 6 8 1,
  .rejected 3 5 0,
  .rejected 0 1 0,
  .rejected 6 7 0,
  .rejected 9 10 0,
  .rejected 2 5 2,
  .rejected 6 8 0,
  .rejected 0 1 0,
  .rejected 7 9 0,
  .rejected 5 7 0,
  .rejected 2 3 0,
  .rejected 0 3 2]

private theorem row65Part32Valid : gapChunkValid 65 32 row65Part32 = true := by
  decide +kernel

private def row65Part64 : List GapCertificate := [
  .rejected 8 9 0,
  .rejected 0 1 0,
  .rejected 8 9 0,
  .rejected 0 3 2,
  .rejected 3 5 0,
  .rejected 4 5 0,
  .rejected 8 10 0,
  .rejected 9 10 0,
  .rejected 0 1 0,
  .rejected 8 9 0,
  .accepted 79 5 9 11 0,
  .accepted 110 7 3 10 2,
  .rejected 5 7 0,
  .rejected 6 7 0,
  .accepted 221 14 0 14 1,
  .rejected 9 11 0,
  .rejected 6 8 1,
  .rejected 0 2 0,
  .rejected 2 4 0,
  .rejected 8 10 1,
  .rejected 7 9 0,
  .rejected 3 4 0,
  .rejected 7 8 0,
  .rejected 7 9 0,
  .rejected 6 7 0,
  .rejected 0 1 0,
  .rejected 4 6 1,
  .rejected 7 9 0,
  .rejected 4 5 0,
  .rejected 0 1 0,
  .rejected 8 9 0,
  .rejected 3 6 2]

private theorem row65Part64Valid : gapChunkValid 65 64 row65Part64 = true := by
  decide +kernel

private def row65Part96 : List GapCertificate := [
  .accepted 96 7 1 15 8,
  .rejected 7 8 0,
  .rejected 5 6 0,
  .rejected 9 10 0,
  .rejected 9 11 1,
  .rejected 9 11 0,
  .rejected 8 9 0,
  .rejected 2 4 0,
  .accepted 78 5 0 10 9,
  .accepted 14 1 7 8 0,
  .rejected 9 10 0,
  .rejected 6 7 0,
  .rejected 0 1 0,
  .rejected 0 1 0,
  .rejected 7 8 0,
  .rejected 7 9 1,
  .rejected 9 10 0,
  .rejected 9 10 0,
  .rejected 5 8 1,
  .rejected 8 10 1,
  .rejected 7 9 1,
  .rejected 7 9 0,
  .rejected 0 1 0,
  .rejected 4 5 0,
  .rejected 4 6 1,
  .rejected 2 4 0,
  .rejected 0 2 0,
  .rejected 4 6 0,
  .rejected 1 2 0,
  .rejected 0 1 0,
  .rejected 9 10 0,
  .rejected 9 10 0]

private theorem row65Part96Valid : gapChunkValid 65 96 row65Part96 = true := by
  decide +kernel

private def row65Part128 : List GapCertificate := [
  .rejected 4 5 0,
  .rejected 5 6 0,
  .rejected 0 1 0,
  .rejected 4 5 0,
  .rejected 9 10 0,
  .rejected 8 9 0,
  .rejected 0 3 1,
  .rejected 5 7 1,
  .rejected 2 4 0,
  .rejected 5 6 0,
  .rejected 4 5 0,
  .rejected 0 1 0,
  .rejected 3 4 0,
  .rejected 8 10 1,
  .rejected 9 10 0,
  .rejected 4 6 0,
  .rejected 3 4 0,
  .rejected 3 4 0,
  .rejected 7 8 0,
  .rejected 7 8 0,
  .rejected 0 1 0,
  .rejected 0 2 0,
  .rejected 0 1 0,
  .rejected 8 9 0,
  .rejected 0 1 0,
  .rejected 7 9 1,
  .rejected 3 4 0,
  .rejected 2 3 0,
  .rejected 7 9 1,
  .accepted 74 5 2 12 1,
  .rejected 9 11 0,
  .rejected 8 9 0]

private theorem row65Part128Valid : gapChunkValid 65 128 row65Part128 = true := by
  decide +kernel

private def row65Part160 : List GapCertificate := [
  .rejected 7 9 1,
  .rejected 9 10 0,
  .rejected 1 2 0,
  .rejected 1 2 0,
  .rejected 9 10 0,
  .rejected 7 9 0,
  .rejected 8 9 0,
  .rejected 9 11 1,
  .accepted 74 5 2 12 4,
  .rejected 7 9 0,
  .rejected 2 3 0,
  .rejected 3 4 0,
  .rejected 7 9 0,
  .rejected 0 1 0,
  .rejected 8 9 0,
  .rejected 0 1 0,
  .rejected 0 2 0,
  .rejected 0 1 0,
  .rejected 7 8 0,
  .rejected 7 8 0,
  .rejected 3 4 0,
  .rejected 3 4 0,
  .rejected 4 6 1,
  .rejected 9 10 0,
  .rejected 8 10 0,
  .rejected 3 4 0,
  .rejected 0 1 0,
  .rejected 4 5 0,
  .rejected 5 6 0,
  .rejected 2 4 1,
  .rejected 5 7 0,
  .rejected 0 3 2]

private theorem row65Part160Valid : gapChunkValid 65 160 row65Part160 = true := by
  decide +kernel

private def row65Part192 : List GapCertificate := [
  .rejected 8 9 0,
  .rejected 9 10 0,
  .rejected 4 5 0,
  .rejected 0 1 0,
  .rejected 5 6 0,
  .rejected 4 5 0,
  .rejected 9 10 0,
  .rejected 9 10 0,
  .rejected 0 1 0,
  .rejected 1 2 0,
  .rejected 4 6 1,
  .rejected 0 2 0,
  .rejected 2 4 1,
  .rejected 4 6 0,
  .rejected 4 5 0,
  .rejected 0 1 0,
  .rejected 7 9 1,
  .rejected 7 9 0,
  .rejected 8 10 0,
  .rejected 5 8 2,
  .rejected 9 10 0,
  .rejected 9 10 0,
  .rejected 7 9 0,
  .rejected 7 8 0,
  .rejected 0 1 0,
  .rejected 0 1 0,
  .rejected 6 7 0,
  .rejected 9 10 0,
  .accepted 14 1 7 8 0,
  .accepted 78 5 0 10 6,
  .rejected 2 4 1,
  .rejected 8 9 0]

private theorem row65Part192Valid : gapChunkValid 65 192 row65Part192 = true := by
  decide +kernel

private def row65Part224 : List GapCertificate := [
  .rejected 9 11 0,
  .rejected 9 11 0,
  .rejected 9 10 0,
  .rejected 5 6 0,
  .rejected 7 8 0,
  .accepted 96 7 1 15 13,
  .rejected 3 6 1,
  .rejected 8 9 0,
  .rejected 0 1 0,
  .rejected 4 5 0,
  .rejected 7 9 1,
  .rejected 4 6 0,
  .rejected 0 1 0,
  .rejected 6 7 0,
  .rejected 7 9 1,
  .rejected 7 8 0,
  .rejected 3 4 0,
  .rejected 7 9 1,
  .rejected 8 10 0,
  .rejected 2 4 1,
  .rejected 0 2 0,
  .rejected 6 8 0,
  .rejected 9 11 1,
  .accepted 221 14 0 14 6,
  .rejected 6 7 0,
  .rejected 5 7 1,
  .accepted 110 7 3 10 5,
  .accepted 79 5 9 11 1,
  .rejected 8 9 0,
  .rejected 0 1 0,
  .rejected 9 10 0,
  .rejected 8 10 1]

private theorem row65Part224Valid : gapChunkValid 65 224 row65Part224 = true := by
  decide +kernel

private def row65Part256 : List GapCertificate := [
  .rejected 4 5 0,
  .rejected 3 5 1,
  .rejected 0 3 1,
  .rejected 8 9 0,
  .rejected 0 1 0,
  .rejected 8 9 0,
  .rejected 0 3 1,
  .rejected 2 3 0,
  .rejected 5 7 0,
  .rejected 7 9 1,
  .rejected 0 1 0,
  .rejected 6 8 1,
  .rejected 2 5 1,
  .rejected 9 10 0,
  .rejected 6 7 0,
  .rejected 0 1 0,
  .rejected 3 5 1,
  .rejected 6 8 0,
  .rejected 5 6 0,
  .rejected 0 1 0,
  .rejected 7 8 0,
  .rejected 4 6 0,
  .rejected 4 5 0,
  .rejected 3 4 0,
  .rejected 4 6 0,
  .rejected 8 9 0,
  .rejected 2 3 0,
  .rejected 2 4 0,
  .rejected 0 2 0,
  .rejected 4 6 0,
  .rejected 8 10 1,
  .rejected 1 8 2]

private theorem row65Part256Valid : gapChunkValid 65 256 row65Part256 = true := by
  decide +kernel

private def row65Part288 : List GapCertificate := [
  .rejected 8 9 0,
  .rejected 0 1 0,
  .rejected 8 9 0,
  .rejected 7 8 0,
  .rejected 7 9 1,
  .rejected 1 3 0,
  .rejected 0 1 0,
  .rejected 6 7 0,
  .rejected 5 6 0,
  .rejected 0 3 1,
  .rejected 0 2 0,
  .rejected 9 11 0,
  .accepted 15 1 0 1 0,
  .rejected 9 10 0,
  .rejected 9 11 0,
  .rejected 9 11 0,
  .rejected 8 10 0,
  .rejected 9 11 1,
  .rejected 9 11 1,
  .rejected 9 10 0,
  .rejected 7 8 0,
  .rejected 4 6 0,
  .rejected 6 7 0,
  .rejected 9 10 0,
  .rejected 8 10 1,
  .accepted 73 5 8 9 0,
  .accepted 193 15 1 7 5,
  .rejected 9 11 0,
  .accepted 72 5 7 9 0,
  .accepted 101 7 1 15 1,
  .accepted 15 1 9 11 0,
  .accepted 183 14 0 14 2]

private theorem row65Part288Valid : gapChunkValid 65 288 row65Part288 = true := by
  decide +kernel

private def row65Part320 : List GapCertificate := [
  .accepted 15 1 9 11 1,
  .rejected 9 10 0,
  .rejected 7 8 0,
  .rejected 4 5 0,
  .rejected 0 1 0]

private theorem row65Part320Valid : gapChunkValid 65 320 row65Part320 = true := by
  decide +kernel

def ramseyGapRow65 : List GapCertificate :=
  row65Part0 ++ row65Part32 ++ row65Part64 ++ row65Part96 ++ row65Part128 ++ row65Part160 ++ row65Part192 ++ row65Part224 ++ row65Part256 ++ row65Part288 ++ row65Part320

theorem ramseyGapRow65Valid : gapRowValid 65 ramseyGapRow65 = true := by
  unfold ramseyGapRow65
  try simp only [List.append_assoc]
  apply gapRow_of_chunk (by simp only [List.length_append]; decide +kernel)
  refine gapChunk_append row65Part0Valid ?_
  refine gapChunk_append row65Part32Valid ?_
  refine gapChunk_append row65Part64Valid ?_
  refine gapChunk_append row65Part96Valid ?_
  refine gapChunk_append row65Part128Valid ?_
  refine gapChunk_append row65Part160Valid ?_
  refine gapChunk_append row65Part192Valid ?_
  refine gapChunk_append row65Part224Valid ?_
  refine gapChunk_append row65Part256Valid ?_
  refine gapChunk_append row65Part288Valid ?_
  exact row65Part320Valid
