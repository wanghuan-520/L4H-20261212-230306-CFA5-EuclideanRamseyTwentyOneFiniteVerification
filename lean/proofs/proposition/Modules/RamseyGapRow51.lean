import RamseyGapCheck

private def row51Part0 : List GapCertificate := [
  .rejected 0 1 0,
  .rejected 0 1 0,
  .rejected 6 7 0,
  .rejected 9 10 0,
  .accepted 56 5 9 11 1,
  .accepted 12 1 0 3 1,
  .accepted 12 1 6 8 1,
  .accepted 56 5 7 9 1,
  .rejected 9 11 1,
  .accepted 161 15 0 18 17,
  .rejected 8 10 0,
  .rejected 9 10 0,
  .rejected 6 7 0,
  .rejected 7 8 0,
  .rejected 9 10 0,
  .rejected 9 11 0,
  .rejected 0 2 0,
  .rejected 0 1 0,
  .rejected 9 11 1,
  .rejected 9 10 0,
  .rejected 9 11 0,
  .rejected 1 3 0,
  .rejected 2 4 0,
  .rejected 0 1 0,
  .rejected 4 5 0,
  .rejected 6 8 0,
  .rejected 7 9 0,
  .rejected 4 5 0,
  .rejected 3 4 0,
  .rejected 8 9 0,
  .rejected 1 8 5,
  .rejected 8 10 0]

private theorem row51Part0Valid : gapChunkValid 51 0 row51Part0 = true := by
  decide +kernel

private def row51Part32 : List GapCertificate := [
  .rejected 0 2 0,
  .rejected 2 4 1,
  .rejected 0 1 0,
  .rejected 8 9 0,
  .rejected 3 4 0,
  .rejected 4 5 0,
  .rejected 0 4 3,
  .rejected 0 1 0,
  .rejected 5 6 0,
  .rejected 6 8 1,
  .rejected 6 7 0,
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
  .rejected 5 6 0,
  .rejected 9 11 0,
  .rejected 3 7 3,
  .accepted 12 1 0 1 0,
  .rejected 7 9 1,
  .rejected 9 11 0,
  .rejected 4 6 0]

private theorem row51Part32Valid : gapChunkValid 51 32 row51Part32 = true := by
  decide +kernel

private def row51Part64 : List GapCertificate := [
  .rejected 9 10 0,
  .rejected 6 8 0,
  .rejected 7 9 0,
  .rejected 3 4 0,
  .rejected 0 1 0,
  .rejected 6 7 0,
  .rejected 8 9 0,
  .rejected 4 6 0,
  .rejected 4 5 0,
  .rejected 0 1 0,
  .rejected 8 9 0,
  .rejected 2 16 6,
  .rejected 7 8 0,
  .rejected 5 6 0,
  .rejected 9 10 0,
  .rejected 7 9 1,
  .rejected 8 9 0,
  .rejected 9 11 0,
  .accepted 58 5 1 11 9,
  .rejected 9 10 0,
  .rejected 5 6 0,
  .rejected 0 1 0,
  .rejected 4 5 0,
  .rejected 7 9 1,
  .rejected 9 10 0,
  .rejected 0 5 3,
  .rejected 8 10 1,
  .rejected 1 3 0,
  .rejected 6 8 0,
  .rejected 5 6 0,
  .rejected 0 1 0,
  .rejected 2 4 0]

private theorem row51Part64Valid : gapChunkValid 51 64 row51Part64 = true := by
  decide +kernel

private def row51Part96 : List GapCertificate := [
  .rejected 0 2 0,
  .rejected 7 8 0,
  .rejected 0 1 0,
  .rejected 9 10 0,
  .rejected 6 8 0,
  .rejected 6 7 0,
  .rejected 0 1 0,
  .rejected 4 5 0,
  .rejected 9 10 0,
  .rejected 3 8 2,
  .rejected 0 2 0,
  .rejected 4 6 0,
  .rejected 4 5 0,
  .rejected 0 1 0,
  .rejected 5 6 0,
  .rejected 9 10 0,
  .rejected 5 7 0,
  .rejected 3 4 0,
  .rejected 8 9 0,
  .rejected 5 7 0,
  .rejected 0 1 0,
  .rejected 0 2 0,
  .rejected 0 1 0,
  .rejected 0 1 0,
  .rejected 7 9 1,
  .rejected 4 5 0,
  .rejected 9 10 0,
  .accepted 12 1 2 7 4,
  .rejected 9 11 0,
  .rejected 8 10 0,
  .rejected 9 10 0,
  .rejected 3 4 0]

private theorem row51Part96Valid : gapChunkValid 51 96 row51Part96 = true := by
  decide +kernel

private def row51Part128 : List GapCertificate := [
  .rejected 3 4 0,
  .rejected 9 10 0,
  .rejected 8 10 1,
  .rejected 9 11 1,
  .accepted 12 1 2 7 1,
  .rejected 9 10 0,
  .rejected 4 5 0,
  .rejected 7 9 0,
  .rejected 0 1 0,
  .rejected 0 1 0,
  .rejected 0 2 1,
  .rejected 0 1 0,
  .rejected 5 7 1,
  .rejected 8 9 0,
  .rejected 3 4 0,
  .rejected 5 7 1,
  .rejected 9 10 0,
  .rejected 5 6 0,
  .rejected 0 1 0,
  .rejected 4 5 0,
  .rejected 4 6 1,
  .rejected 0 2 1,
  .rejected 3 8 3,
  .rejected 9 10 0,
  .rejected 4 5 0,
  .rejected 0 1 0,
  .rejected 6 7 0,
  .rejected 6 8 1,
  .rejected 9 10 0,
  .rejected 0 1 0,
  .rejected 7 8 0,
  .rejected 0 2 1]

private theorem row51Part128Valid : gapChunkValid 51 128 row51Part128 = true := by
  decide +kernel

private def row51Part160 : List GapCertificate := [
  .rejected 2 4 1,
  .rejected 0 1 0,
  .rejected 5 6 0,
  .rejected 6 8 1,
  .rejected 1 3 1,
  .rejected 8 10 0,
  .rejected 0 5 2,
  .rejected 9 10 0,
  .rejected 7 9 0,
  .rejected 4 5 0,
  .rejected 0 1 0,
  .rejected 5 6 0,
  .rejected 9 10 0,
  .accepted 58 5 1 11 6,
  .rejected 9 11 1,
  .rejected 8 9 0,
  .rejected 7 9 0,
  .rejected 9 10 0,
  .rejected 5 6 0,
  .rejected 7 8 0,
  .rejected 2 16 1,
  .rejected 8 9 0,
  .rejected 0 1 0,
  .rejected 4 5 0,
  .rejected 4 6 1,
  .rejected 8 9 0,
  .rejected 6 7 0,
  .rejected 0 1 0,
  .rejected 3 4 0,
  .rejected 7 9 1,
  .rejected 6 8 1,
  .rejected 9 10 0]

private theorem row51Part160Valid : gapChunkValid 51 160 row51Part160 = true := by
  decide +kernel

private def row51Part192 : List GapCertificate := [
  .rejected 4 6 1,
  .rejected 9 11 1,
  .rejected 7 9 0,
  .accepted 12 1 0 1 0,
  .rejected 3 7 3,
  .rejected 9 11 1,
  .rejected 5 6 0,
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
  .rejected 6 7 0,
  .rejected 6 8 0,
  .rejected 5 6 0,
  .rejected 0 1 0,
  .rejected 0 4 3,
  .rejected 4 5 0,
  .rejected 3 4 0,
  .rejected 8 9 0,
  .rejected 0 1 0,
  .rejected 2 4 0,
  .rejected 0 2 0]

private theorem row51Part192Valid : gapChunkValid 51 192 row51Part192 = true := by
  decide +kernel

private def row51Part224 : List GapCertificate := [
  .rejected 8 10 0,
  .rejected 1 8 2,
  .rejected 8 9 0,
  .rejected 3 4 0,
  .rejected 4 5 0,
  .rejected 7 9 1,
  .rejected 6 8 1,
  .rejected 4 5 0,
  .rejected 0 1 0,
  .rejected 2 4 1,
  .rejected 1 3 1,
  .rejected 9 11 0,
  .rejected 9 10 0,
  .rejected 9 11 0,
  .rejected 0 1 0,
  .rejected 0 2 1,
  .rejected 9 11 1,
  .rejected 9 10 0,
  .rejected 7 8 0,
  .rejected 6 7 0,
  .rejected 9 10 0,
  .rejected 8 10 1,
  .accepted 161 15 0 18 10,
  .rejected 9 11 0,
  .accepted 56 5 7 9 0,
  .accepted 12 1 6 8 0,
  .accepted 12 1 0 3 2,
  .accepted 56 5 9 11 0,
  .rejected 9 10 0,
  .rejected 6 7 0,
  .rejected 0 1 0]

private theorem row51Part224Valid : gapChunkValid 51 224 row51Part224 = true := by
  decide +kernel

def ramseyGapRow51 : List GapCertificate :=
  row51Part0 ++ row51Part32 ++ row51Part64 ++ row51Part96 ++ row51Part128 ++ row51Part160 ++ row51Part192 ++ row51Part224

theorem ramseyGapRow51Valid : gapRowValid 51 ramseyGapRow51 = true := by
  unfold ramseyGapRow51
  try simp only [List.append_assoc]
  apply gapRow_of_chunk (by simp only [List.length_append]; decide +kernel)
  refine gapChunk_append row51Part0Valid ?_
  refine gapChunk_append row51Part32Valid ?_
  refine gapChunk_append row51Part64Valid ?_
  refine gapChunk_append row51Part96Valid ?_
  refine gapChunk_append row51Part128Valid ?_
  refine gapChunk_append row51Part160Valid ?_
  refine gapChunk_append row51Part192Valid ?_
  exact row51Part224Valid
