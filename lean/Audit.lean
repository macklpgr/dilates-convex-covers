import ConvexCovers.Main
import ConvexCovers.Starting
import ConvexCovers.Tradeoff
import ConvexCovers.Minimum
import ConvexCovers.OneScale
#print Bukh.question14
#print Bukh.integerQuestion
#print Bukh.admissible
#print Bukh.doubling
#print Bukh.atExponent
#check Bukh.image_iff
#print Bukh.Model
#print Bukh.convexPFR
#print Bukh.lengthCover
#check Bukh.count
#check Bukh.geometric_bound
#check Bukh.length_linear
#check Bukh.pfr_linear
#print axioms Bukh.image_iff
#print axioms Bukh.specializes
#print axioms Bukh.count
#print axioms Bukh.geometric_bound
#print axioms Bukh.length_linear
#print axioms Bukh.pfr_linear
#print Bukh.CosetModel
#check Bukh.coset_bound
#check Bukh.Entropy.growth_law
#print axioms Bukh.coset_bound
#print axioms Bukh.Entropy.growth_law
#print Bukh.coverTradeoff
#print Bukh.upperPrice
#print Bukh.price
#check Bukh.balanced_of_cover
#check Bukh.fixed_range_of_cover
#print axioms Bukh.balanced_of_cover
#print axioms Bukh.fixed_range_of_cover
#print Projections.Dilate.Gibbs.spread
#print Projections.Dilate.noise
#print Projections.Dilate.Z
#print Bukh.delta
#print Bukh.regularScale
#check Bukh.one_scale
#check Bukh.linear_of_scale
#print axioms Bukh.one_scale
#print axioms Bukh.linear_of_scale

#print Bukh.Body
#print Bukh.Covers
#print Bukh.plus
#print Bukh.realVec
#print Bukh.totalSize
#print Bukh.ProperCover
#print Bukh.LargeModels
#check Bukh.Weak.weak_PFR_int
#check Bukh.Entropy.horizon_law
#check Bukh.Entropy.overlap
#check Bukh.Entropy.flat
#check Bukh.Fourier.local_parseval
#check Bukh.Fourier.spectrum_count
#check Bukh.Fourier.outer_bound
#check Bukh.Fourier.phase_closeness
#check Bukh.lift_phases
#check Bukh.heavy_fibres
#check Bukh.weak_lift
#check Bukh.lift_rank
#check Bukh.body_lift
#check Bukh.phase_set
#check Bukh.construct_cover
#check Bukh.cover
#check Bukh.starting_cover
#check Bukh.small_subgroup
#check Bukh.small_coset
#check Bukh.normalize
#check Bukh.large_models
#check Bukh.cover_tradeoff
#check Bukh.count_total
#check Bukh.bit_height
#check Bukh.balanced
#check Bukh.fixed_range
#print axioms Bukh.Weak.weak_PFR_int
#print axioms Bukh.Entropy.horizon_law
#print axioms Bukh.Entropy.overlap
#print axioms Bukh.Entropy.flat
#print axioms Bukh.Fourier.local_parseval
#print axioms Bukh.Fourier.spectrum_count
#print axioms Bukh.Fourier.outer_bound
#print axioms Bukh.Fourier.phase_closeness
#print axioms Bukh.lift_phases
#print axioms Bukh.heavy_fibres
#print axioms Bukh.weak_lift
#print axioms Bukh.lift_rank
#print axioms Bukh.body_lift
#print axioms Bukh.phase_set
#print axioms Bukh.construct_cover
#print axioms Bukh.cover
#print axioms Bukh.starting_cover
#print axioms Bukh.small_subgroup
#print axioms Bukh.small_coset
#print axioms Bukh.normalize
#print axioms Bukh.large_models
#print axioms Bukh.cover_tradeoff
#print axioms Bukh.count_total
#print axioms Bukh.bit_height
#print axioms Bukh.balanced
#print axioms Bukh.fixed_range

-- Both endpoints at length two, mixed signs with zero, and the empty list.
example : Bukh.admissible [-4,4] := by norm_num [Bukh.admissible]
example : Bukh.admissible [-8,0,8] := by norm_num [Bukh.admissible]
example : Bukh.admissible [] := by simp [Bukh.admissible]
example : Bukh.totalSize [0,0] = 1 := by
  norm_num [Bukh.totalSize, Fin.sum_univ_succ]
