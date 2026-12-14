import RamseyGapCheck

private def row47Part0 : List GapCertificate := [
  .rejected 0 1 0,
  .rejected 1 2 0,
  .rejected 7 8 0,
  .rejected 9 10 0,
  .accepted 19 2 5 7 1,
  .accepted 11 1 9 11 1,
  .accepted 199 20 1 5 3,
  .rejected 9 11 1,
  .accepted 139 15 1 7 4,
  .accepted 923 85 1 18 16,
  .rejected 9 10 0,
  .rejected 6 7 0,
  .rejected 7 8 0,
  .rejected 9 10 0,
  .rejected 7 8 0,
  .rejected 8 10 1,
  .rejected 9 11 1,
  .rejected 9 10 0,
  .accepted 11 1 8 9 0,
  .rejected 8 10 0,
  .rejected 4 6 0,
  .rejected 5 6 0,
  .rejected 6 7 0,
  .rejected 7 8 0,
  .rejected 7 9 0,
  .rejected 4 5 0,
  .rejected 0 1 0,
  .rejected 5 6 0,
  .rejected 5 7 0,
  .rejected 0 2 0,
  .rejected 5 7 1,
  .rejected 2 3 0]

private theorem row47Part0Valid : gapChunkValid 47 0 row47Part0 = true := by
  decide +kernel

private def row47Part32 : List GapCertificate := [
  .rejected 8 9 0,
  .rejected 1 2 0,
  .rejected 4 5 0,
  .rejected 0 4 3,
  .rejected 0 1 0,
  .rejected 5 6 0,
  .rejected 6 8 1,
  .rejected 0 1 0,
  .rejected 6 8 0,
  .rejected 9 10 0,
  .rejected 7 8 0,
  .rejected 0 1 0,
  .rejected 7 9 0,
  .rejected 9 10 0,
  .rejected 8 9 0,
  .rejected 0 1 0,
  .rejected 8 9 0,
  .rejected 0 2 0,
  .rejected 4 5 0,
  .rejected 9 10 0,
  .rejected 3 4 0,
  .rejected 8 9 0,
  .rejected 3 10 2,
  .rejected 5 7 0,
  .rejected 0 1 0,
  .rejected 5 7 0,
  .rejected 4 6 0,
  .rejected 9 10 0,
  .rejected 8 10 1,
  .rejected 9 10 0,
  .rejected 2 3 0,
  .rejected 7 8 0]

private theorem row47Part32Valid : gapChunkValid 47 32 row47Part32 = true := by
  decide +kernel

private def row47Part64 : List GapCertificate := [
  .rejected 0 1 0,
  .rejected 4 6 1,
  .rejected 7 9 0,
  .rejected 0 1 0,
  .rejected 8 9 0,
  .rejected 3 8 2,
  .rejected 8 9 0,
  .rejected 5 6 0,
  .rejected 9 10 0,
  .rejected 7 9 1,
  .rejected 8 9 0,
  .accepted 32 3 1 13 7,
  .accepted 54 5 9 10 0,
  .rejected 8 9 0,
  .rejected 0 1 0,
  .rejected 1 2 0,
  .rejected 6 7 0,
  .rejected 9 10 0,
  .rejected 0 5 3,
  .rejected 8 10 1,
  .rejected 0 2 1,
  .rejected 2 3 0,
  .rejected 5 6 0,
  .rejected 6 8 1,
  .rejected 0 2 0,
  .rejected 4 6 0,
  .rejected 3 4 0,
  .rejected 6 7 0,
  .rejected 9 10 0,
  .rejected 6 7 0,
  .rejected 0 1 0,
  .rejected 7 8 0]

private theorem row47Part64Valid : gapChunkValid 47 64 row47Part64 = true := by
  decide +kernel

private def row47Part96 : List GapCertificate := [
  .rejected 8 9 0,
  .rejected 0 3 1,
  .rejected 0 2 0,
  .rejected 0 1 0,
  .rejected 7 8 0,
  .rejected 0 1 0,
  .rejected 9 10 0,
  .rejected 5 7 0,
  .rejected 3 4 0,
  .rejected 8 9 0,
  .rejected 8 9 0,
  .rejected 0 1 0,
  .rejected 5 6 0,
  .rejected 8 9 0,
  .rejected 5 6 0,
  .rejected 6 7 0,
  .rejected 1 2 0,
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
  .rejected 1 2 0,
  .rejected 6 7 0,
  .rejected 5 6 0,
  .rejected 8 9 0,
  .rejected 5 6 0]

private theorem row47Part96Valid : gapChunkValid 47 96 row47Part96 = true := by
  decide +kernel

private def row47Part128 : List GapCertificate := [
  .rejected 0 1 0,
  .rejected 8 9 0,
  .rejected 8 9 0,
  .rejected 3 4 0,
  .rejected 5 7 1,
  .rejected 9 10 0,
  .rejected 0 1 0,
  .rejected 7 8 0,
  .rejected 0 1 0,
  .rejected 0 2 0,
  .rejected 0 3 2,
  .rejected 8 9 0,
  .rejected 7 8 0,
  .rejected 0 1 0,
  .rejected 6 7 0,
  .rejected 9 10 0,
  .rejected 6 7 0,
  .rejected 3 4 0,
  .rejected 4 6 1,
  .rejected 0 2 0,
  .rejected 6 8 0,
  .rejected 5 6 0,
  .rejected 2 3 0,
  .rejected 0 2 0,
  .rejected 8 10 0,
  .rejected 0 5 2,
  .rejected 9 10 0,
  .rejected 6 7 0,
  .rejected 1 2 0,
  .rejected 0 1 0,
  .rejected 8 9 0,
  .accepted 54 5 9 10 0]

private theorem row47Part128Valid : gapChunkValid 47 128 row47Part128 = true := by
  decide +kernel

private def row47Part160 : List GapCertificate := [
  .accepted 32 3 1 13 11,
  .rejected 8 9 0,
  .rejected 7 9 0,
  .rejected 9 10 0,
  .rejected 5 6 0,
  .rejected 8 9 0,
  .rejected 3 8 3,
  .rejected 8 9 0,
  .rejected 0 1 0,
  .rejected 7 9 1,
  .rejected 4 6 0,
  .rejected 0 1 0,
  .rejected 7 8 0,
  .rejected 2 3 0,
  .rejected 9 10 0,
  .rejected 8 10 0,
  .rejected 9 10 0,
  .rejected 4 6 1,
  .rejected 5 7 1,
  .rejected 0 1 0,
  .rejected 5 7 1,
  .rejected 3 10 5,
  .rejected 8 9 0,
  .rejected 3 4 0,
  .rejected 9 10 0,
  .rejected 4 5 0,
  .rejected 0 2 0,
  .rejected 8 9 0,
  .rejected 0 1 0,
  .rejected 8 9 0,
  .rejected 9 10 0,
  .rejected 7 9 0]

private theorem row47Part160Valid : gapChunkValid 47 160 row47Part160 = true := by
  decide +kernel

private def row47Part192 : List GapCertificate := [
  .rejected 0 1 0,
  .rejected 7 8 0,
  .rejected 9 10 0,
  .rejected 6 8 1,
  .rejected 0 1 0,
  .rejected 6 8 0,
  .rejected 5 6 0,
  .rejected 0 1 0,
  .rejected 0 4 3,
  .rejected 4 5 0,
  .rejected 1 2 0,
  .rejected 8 9 0,
  .rejected 2 3 0,
  .rejected 5 7 0,
  .rejected 0 2 1,
  .rejected 5 7 1,
  .rejected 5 6 0,
  .rejected 0 1 0,
  .rejected 4 5 0,
  .rejected 7 9 1,
  .rejected 7 8 0,
  .rejected 6 7 0,
  .rejected 5 6 0,
  .rejected 4 6 1,
  .rejected 8 10 1,
  .accepted 11 1 8 9 0,
  .rejected 9 10 0,
  .rejected 9 11 0,
  .rejected 8 10 0,
  .rejected 7 8 0,
  .rejected 9 10 0,
  .rejected 7 8 0]

private theorem row47Part192Valid : gapChunkValid 47 192 row47Part192 = true := by
  decide +kernel

private def row47Part224 : List GapCertificate := [
  .rejected 6 7 0,
  .rejected 9 10 0,
  .accepted 923 85 1 18 1,
  .accepted 139 15 1 7 5,
  .rejected 9 11 0,
  .accepted 199 20 1 5 3,
  .accepted 11 1 9 11 0,
  .accepted 19 2 5 7 0,
  .rejected 9 10 0,
  .rejected 7 8 0,
  .rejected 1 2 0]

private theorem row47Part224Valid : gapChunkValid 47 224 row47Part224 = true := by
  decide +kernel

def ramseyGapRow47 : List GapCertificate :=
  row47Part0 ++ row47Part32 ++ row47Part64 ++ row47Part96 ++ row47Part128 ++ row47Part160 ++ row47Part192 ++ row47Part224

theorem ramseyGapRow47Valid : gapRowValid 47 ramseyGapRow47 = true := by
  unfold ramseyGapRow47
  try simp only [List.append_assoc]
  apply gapRow_of_chunk rfl
  refine gapChunk_append row47Part0Valid ?_
  refine gapChunk_append row47Part32Valid ?_
  refine gapChunk_append row47Part64Valid ?_
  refine gapChunk_append row47Part96Valid ?_
  refine gapChunk_append row47Part128Valid ?_
  refine gapChunk_append row47Part160Valid ?_
  refine gapChunk_append row47Part192Valid ?_
  exact row47Part224Valid
