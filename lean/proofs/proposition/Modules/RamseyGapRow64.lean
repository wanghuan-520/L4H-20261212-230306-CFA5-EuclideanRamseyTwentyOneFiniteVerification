import RamseyGapCheck

private def row64Part0 : List GapCertificate := [
  .rejected 0 1 0,
  .rejected 0 1 0,
  .rejected 4 5 0,
  .rejected 7 8 0,
  .rejected 9 10 0,
  .accepted 14 1 9 11 0,
  .accepted 228 17 0 17 9,
  .accepted 29 2 9 11 1,
  .accepted 96 7 1 15 6,
  .accepted 208 15 3 15 5,
  .rejected 9 11 1,
  .accepted 188 15 1 7 4,
  .accepted 68 5 8 9 0,
  .rejected 8 10 0,
  .rejected 9 10 0,
  .rejected 6 7 0,
  .rejected 7 8 0,
  .rejected 6 7 0,
  .rejected 9 10 0,
  .rejected 7 8 0,
  .rejected 0 2 0,
  .rejected 8 10 1,
  .rejected 9 11 1,
  .rejected 9 11 0,
  .rejected 9 10 0,
  .rejected 9 11 0,
  .rejected 7 9 1,
  .rejected 0 2 1,
  .rejected 1 2 0,
  .rejected 0 1 0,
  .rejected 6 7 0,
  .rejected 7 8 0]

private theorem row64Part0Valid : gapChunkValid 64 0 row64Part0 = true := by
  decide +kernel

private def row64Part32 : List GapCertificate := [
  .rejected 0 2 0,
  .rejected 7 8 0,
  .rejected 4 5 0,
  .rejected 4 5 0,
  .rejected 5 6 0,
  .rejected 5 6 0,
  .rejected 5 7 0,
  .rejected 8 10 0,
  .rejected 0 2 0,
  .rejected 5 7 1,
  .rejected 2 3 0,
  .rejected 3 4 0,
  .rejected 8 9 0,
  .rejected 3 4 0,
  .rejected 0 1 0,
  .rejected 9 10 0,
  .rejected 8 9 0,
  .rejected 0 1 0,
  .rejected 5 6 0,
  .rejected 2 4 1,
  .rejected 3 5 0,
  .rejected 5 6 0,
  .rejected 4 5 0,
  .rejected 9 10 0,
  .rejected 2 5 2,
  .rejected 0 2 0,
  .rejected 0 1 0,
  .rejected 8 9 0,
  .rejected 0 2 0,
  .rejected 0 1 0,
  .rejected 0 3 2,
  .rejected 6 7 0]

private theorem row64Part32Valid : gapChunkValid 64 32 row64Part32 = true := by
  decide +kernel

private def row64Part64 : List GapCertificate := [
  .rejected 0 1 0,
  .rejected 8 9 0,
  .rejected 0 3 1,
  .rejected 3 5 0,
  .rejected 4 5 0,
  .rejected 8 10 0,
  .rejected 9 10 0,
  .rejected 0 1 0,
  .rejected 8 9 0,
  .rejected 9 11 0,
  .rejected 3 7 3,
  .rejected 5 7 0,
  .rejected 6 7 0,
  .accepted 205 14 0 14 1,
  .rejected 8 10 0,
  .rejected 4 6 0,
  .rejected 0 1 0,
  .rejected 4 6 1,
  .rejected 5 7 1,
  .rejected 9 10 0,
  .rejected 3 4 0,
  .rejected 7 8 0,
  .rejected 7 8 0,
  .rejected 2 3 0,
  .rejected 8 9 0,
  .rejected 4 6 0,
  .rejected 7 9 0,
  .rejected 3 4 0,
  .rejected 5 6 0,
  .rejected 8 9 0,
  .rejected 3 8 2,
  .accepted 15 1 8 9 0]

private theorem row64Part64Valid : gapChunkValid 64 64 row64Part64 = true := by
  decide +kernel

private def row64Part96 : List GapCertificate := [
  .rejected 0 1 0,
  .rejected 4 5 0,
  .rejected 9 10 0,
  .rejected 0 2 1,
  .rejected 8 9 0,
  .rejected 0 1 0,
  .accepted 15 1 9 11 0,
  .accepted 72 5 1 11 9,
  .rejected 9 10 0,
  .rejected 6 7 0,
  .rejected 0 1 0,
  .rejected 0 1 0,
  .rejected 4 5 0,
  .rejected 6 7 0,
  .rejected 9 10 0,
  .rejected 9 10 0,
  .rejected 0 6 2,
  .rejected 8 10 1,
  .rejected 7 9 1,
  .rejected 7 9 0,
  .rejected 0 1 0,
  .rejected 5 6 0,
  .rejected 0 1 0,
  .rejected 2 4 0,
  .rejected 0 2 0,
  .rejected 0 2 1,
  .rejected 0 1 0,
  .rejected 0 1 0,
  .rejected 6 7 0,
  .rejected 9 10 0,
  .rejected 4 5 0,
  .rejected 5 6 0]

private theorem row64Part96Valid : gapChunkValid 64 96 row64Part96 = true := by
  decide +kernel

private def row64Part128 : List GapCertificate := [
  .rejected 0 1 0,
  .rejected 4 5 0,
  .rejected 9 10 0,
  .rejected 8 9 0,
  .rejected 0 3 1,
  .rejected 0 2 0,
  .rejected 0 2 0,
  .rejected 5 6 0,
  .rejected 7 8 0,
  .rejected 0 1 0,
  .rejected 3 4 0,
  .rejected 9 10 0,
  .rejected 9 10 0,
  .rejected 4 6 0,
  .rejected 0 1 0,
  .rejected 8 9 0,
  .rejected 7 8 0,
  .rejected 7 8 0,
  .rejected 0 1 0,
  .rejected 6 7 0,
  .rejected 0 1 0,
  .rejected 3 4 0,
  .rejected 6 7 0,
  .rejected 6 7 0,
  .rejected 4 5 0,
  .rejected 9 10 0,
  .rejected 2 9 6,
  .rejected 9 11 0,
  .rejected 9 10 0,
  .rejected 8 10 0,
  .rejected 9 10 0,
  .rejected 5 6 0]

private theorem row64Part128Valid : gapChunkValid 64 128 row64Part128 = true := by
  decide +kernel

private def row64Part160 : List GapCertificate := [
  .rejected 0 1 0,
  .rejected 5 6 0,
  .rejected 9 10 0,
  .rejected 8 10 1,
  .rejected 9 10 0,
  .rejected 9 11 1,
  .rejected 2 9 1,
  .rejected 9 10 0,
  .rejected 4 5 0,
  .rejected 6 7 0,
  .rejected 6 7 0,
  .rejected 3 4 0,
  .rejected 0 1 0,
  .rejected 6 7 0,
  .rejected 0 1 0,
  .rejected 7 8 0,
  .rejected 7 8 0,
  .rejected 8 9 0,
  .rejected 0 1 0,
  .rejected 4 6 1,
  .rejected 9 10 0,
  .rejected 9 10 0,
  .rejected 3 4 0,
  .rejected 0 1 0,
  .rejected 7 8 0,
  .rejected 5 6 0,
  .rejected 0 2 1,
  .rejected 0 2 1,
  .rejected 0 3 2,
  .rejected 8 9 0,
  .rejected 9 10 0,
  .rejected 4 5 0]

private theorem row64Part160Valid : gapChunkValid 64 160 row64Part160 = true := by
  decide +kernel

private def row64Part192 : List GapCertificate := [
  .rejected 0 1 0,
  .rejected 5 6 0,
  .rejected 4 5 0,
  .rejected 9 10 0,
  .rejected 6 7 0,
  .rejected 0 1 0,
  .rejected 0 1 0,
  .rejected 0 2 0,
  .rejected 0 2 0,
  .rejected 2 4 1,
  .rejected 0 1 0,
  .rejected 5 6 0,
  .rejected 0 1 0,
  .rejected 7 9 1,
  .rejected 7 9 0,
  .rejected 8 10 0,
  .rejected 0 6 1,
  .rejected 9 10 0,
  .rejected 9 10 0,
  .rejected 6 7 0,
  .rejected 4 5 0,
  .rejected 0 1 0,
  .rejected 0 1 0,
  .rejected 6 7 0,
  .rejected 9 10 0,
  .accepted 72 5 1 11 6,
  .accepted 15 1 9 11 1,
  .rejected 0 1 0,
  .rejected 8 9 0,
  .rejected 0 2 0,
  .rejected 9 10 0,
  .rejected 4 5 0]

private theorem row64Part192Valid : gapChunkValid 64 192 row64Part192 = true := by
  decide +kernel

private def row64Part224 : List GapCertificate := [
  .rejected 0 1 0,
  .accepted 15 1 8 9 0,
  .rejected 3 8 3,
  .rejected 8 9 0,
  .rejected 5 6 0,
  .rejected 3 4 0,
  .rejected 7 9 1,
  .rejected 4 6 1,
  .rejected 8 9 0,
  .rejected 2 3 0,
  .rejected 7 8 0,
  .rejected 7 8 0,
  .rejected 3 4 0,
  .rejected 9 10 0,
  .rejected 5 7 0,
  .rejected 4 6 0,
  .rejected 0 1 0,
  .rejected 4 6 1,
  .rejected 8 10 1,
  .accepted 205 14 0 14 6,
  .rejected 6 7 0,
  .rejected 5 7 1,
  .rejected 3 7 3,
  .rejected 9 11 1,
  .rejected 8 9 0,
  .rejected 0 1 0,
  .rejected 9 10 0,
  .rejected 8 10 1,
  .rejected 4 5 0,
  .rejected 3 5 1,
  .rejected 0 3 1,
  .rejected 8 9 0]

private theorem row64Part224Valid : gapChunkValid 64 224 row64Part224 = true := by
  decide +kernel

private def row64Part256 : List GapCertificate := [
  .rejected 0 1 0,
  .rejected 6 7 0,
  .rejected 0 3 1,
  .rejected 0 1 0,
  .rejected 0 2 0,
  .rejected 8 9 0,
  .rejected 0 1 0,
  .rejected 0 2 1,
  .rejected 2 5 1,
  .rejected 9 10 0,
  .rejected 4 5 0,
  .rejected 5 6 0,
  .rejected 3 5 1,
  .rejected 2 4 0,
  .rejected 5 6 0,
  .rejected 0 1 0,
  .rejected 8 9 0,
  .rejected 9 10 0,
  .rejected 0 1 0,
  .rejected 3 4 0,
  .rejected 8 9 0,
  .rejected 3 4 0,
  .rejected 2 3 0,
  .rejected 5 7 0,
  .rejected 0 2 0,
  .rejected 8 10 0,
  .rejected 5 7 1,
  .rejected 5 6 0,
  .rejected 5 6 0,
  .rejected 4 5 0,
  .rejected 4 5 0,
  .rejected 7 8 0]

private theorem row64Part256Valid : gapChunkValid 64 256 row64Part256 = true := by
  decide +kernel

private def row64Part288 : List GapCertificate := [
  .rejected 0 2 0,
  .rejected 7 8 0,
  .rejected 6 7 0,
  .rejected 0 1 0,
  .rejected 1 2 0,
  .rejected 0 2 0,
  .rejected 7 9 0,
  .rejected 9 11 0,
  .rejected 9 10 0,
  .rejected 9 11 1,
  .rejected 9 11 0,
  .rejected 8 10 0,
  .rejected 0 2 0,
  .rejected 7 8 0,
  .rejected 9 10 0,
  .rejected 6 7 0,
  .rejected 7 8 0,
  .rejected 6 7 0,
  .rejected 9 10 0,
  .rejected 8 10 1,
  .accepted 68 5 8 9 0,
  .accepted 188 15 1 7 5,
  .rejected 9 11 0,
  .accepted 208 15 3 15 1,
  .accepted 96 7 1 15 1,
  .accepted 29 2 9 11 0,
  .accepted 228 17 0 17 8,
  .accepted 14 1 9 11 0,
  .rejected 9 10 0,
  .rejected 7 8 0,
  .rejected 4 5 0,
  .rejected 0 1 0]

private theorem row64Part288Valid : gapChunkValid 64 288 row64Part288 = true := by
  decide +kernel

def ramseyGapRow64 : List GapCertificate :=
  row64Part0 ++ row64Part32 ++ row64Part64 ++ row64Part96 ++ row64Part128 ++ row64Part160 ++ row64Part192 ++ row64Part224 ++ row64Part256 ++ row64Part288

theorem ramseyGapRow64Valid : gapRowValid 64 ramseyGapRow64 = true := by
  unfold ramseyGapRow64
  try simp only [List.append_assoc]
  apply gapRow_of_chunk (by simp only [List.length_append]; decide +kernel)
  refine gapChunk_append row64Part0Valid ?_
  refine gapChunk_append row64Part32Valid ?_
  refine gapChunk_append row64Part64Valid ?_
  refine gapChunk_append row64Part96Valid ?_
  refine gapChunk_append row64Part128Valid ?_
  refine gapChunk_append row64Part160Valid ?_
  refine gapChunk_append row64Part192Valid ?_
  refine gapChunk_append row64Part224Valid ?_
  refine gapChunk_append row64Part256Valid ?_
  exact row64Part288Valid
