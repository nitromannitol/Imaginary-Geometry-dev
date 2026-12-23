import IGBlueprint.Lib.N50_2FinSdt
import IGBlueprint.Lib.N50_2FinSpc
import IGBlueprint.Lib.N50_2FinTyp

/-!
# Node 50.2, the stems of the banks: the bank and the codes of the plane field

`Bdg K z u W g`: in the disk of the walls `W` at `z` which contains `u`, the field `g` comes from a plane field, and each part of a bank before its first
visit of the boundary is, in the plane, a start of a code of this field at the fixed point `u`. No ray of the half-plane is mentioned, so this
property can be moved from the samples to fixed targets. `bdg_det`: it holds for one host. `code_end`: the codes are starts of the plane rays and end outside.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N50_2Fin

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N43_1Fin IGBlueprint.Lib.N28_4Fin
open IGBlueprint.Lib.N32_3Fin (Smp id_law)
open IGBlueprint.Lib.N36_2Fin (Wp ang code_branch ae_codeO stp exit_trk codeO_congr)
open IGBlueprint.Lib.N63_1Fin (exch_exch)
open IGBlueprint.Host (follows)

local notation "I" => unitInterval
local notation "fro" => (frontier half : Set Sph)

/-- The code of the plane field at `u`, for the ray which bounds the side `s`. -/
abbrev cde (k : ℝ) (u : ℂ) (s : Side) (i : Wp) (h : PlaneField) : Curve :=
  codeO (sd k) u (ang s.opp * (sd k).σ) (ratW _ i).1 (ratW _ i).2 (restrictField (ratW (univ : Set ℂ) i).2 h)

/-- **The banks and the plane field.** -/
def Bdg (K : ℝ) (z u : ℂ) (W : Walls) (g : HField) : Prop :=
  ∃ h : PlaneField, -(diskAt (dual K) W .right (u - z)).unsigned (dual K) z h = g ∧ ∀ s : Side, ∃ A : Curve,
    A = (geometricBanks K .bare (tgt (dual K) z u W) g s).map (coverOut (tgt (dual K) z u W)) ∧
    0 < A.firstTime fro ∧ A.run (A.firstTime fro) ∈ fro ∧ ∀ y ∈ Ico 0 (A.firstTime fro), (A.part 0 y).trace ⊆ half ∧
      ∃ i : Wp, u ∈ points (ratW _ i).1 ∧ closure (points (ratW _ i).2) ⊆ points ((diskAt (dual K) W .right (u - z)).window z) ∧
        ((A.part 0 y).map ((diskAt (dual K) W .right (u - z)).chartAt z ∘ exchange)).Prefix (cde (dual K) u s i h)

/-- **The codes at a label** are starts of the branches and end outside of their window. -/
theorem code_end {k : ℝ} (hk : flowing k) {v : ℂ} {A : Side → PlaneField → Ray} (hA : ∀ e, Smp k v (ang e) (A e)) :
    ∀ᵐ h ∂plaw (sd k), ∀ i : Wp, v ∈ points (ratW _ i).1 → ∀ (s : Side) (h' : PlaneField), fieldCongr (sd k).r h h' →
      (cde k v s i h').Prefix (planeBranch v (A s.opp h)) ∧ (cde k v s i h').finish ∉ pt '' points (ratW (univ : Set ℂ) i).1 := by
  refine ae_all_iff.2 fun i => ?_
  by_cases hv : v ∈ points (ratW (univ : Set ℂ) i).1
  swap
  · exact ae_of_all _ fun h a => absurd a hv
  have hW := (ratW_basis (univ : Set ℂ)).pair i
  obtain ⟨F, hF⟩ := N43_1Fin.version_of N43_2Fin.frozen28_3 hk
  have hn : ∀ᵐ h ∂plaw (sd k), ∀ e : Side, Nice (ray F (ang e) v h) := by
    filter_upwards [N32_1Fin.worldStep hk hF {v} (countable_singleton v)] with h Wd e
    cases e with
    | left => exact Wd.nL v rfl
    | right => exact Wd.nR v rfl
  have h3 : ∀ᵐ h ∂plaw (sd k), ∀ e : Side, _ := ae_all_iff.2 fun e : Side => ae_codeO (θ := ang e) hk hF hW hv
  filter_upwards [code_branch hk hA hW hv, hn, h3] with h g1 g2 g3 _ s h' h4
  refine ⟨g1 s.opp h' h4, ?_⟩
  have e : cde k v s i h' = stp (ray F (ang s.opp) v h) (ratW _ i).1 v :=
    (codeO_congr (N29_12Fin.fc_restrict le_top h4)).symm.trans (g3 s.opp)
  obtain ⟨T, -, h5, y, h6⟩ := exit_trk (z := v) (g2 s.opp) hv hW.ins.1
  rw [e, h6, N43_2Fin.crv_finish y]
  rintro ⟨w, hw, h7⟩
  exact h5 (OnePoint.coe_injective h7 ▸ hw)

variable {d : Host}

theorem over_zero (S : Site d) : d.outC (coverOut d.q (pt 0)) = pt d.u := by
  show d.inC (exchange (exchange (coverIn d.q (pt 0)))) = _
  rw [exch_exch, show coverIn d.q (pt 0) = pt d.q by
    show diskToHalf d.q (coverDisk d.q (pt 0)) = _
    rw [N57_2Fin.cov_zero]
    show (if (0 : ℂ) = 1 then pole else pt ((d.q - 0 * star d.q) / (1 - 0))) = _
    rw [ite_eq_right zero_ne_one, zero_mul, sub_zero, sub_zero, div_one]]
  exact S.q_eq

/-- **One host.** -/
theorem bdg_det (hc : d.clean) (S : Site d) (R : resolved d) (X : N63_1Fin.Sit d) (hA : N63_1Fin.Arcs d.K (depth d) (field d))
    {Z : BankPair} (hZ : N56_9Fin.properShape d.K .bare d.q d.g Z) (hf : ∀ s, ∃ A, follows d s A)
    (hC : ∀ i : Wp, d.u ∈ points (ratW _ i).1 → ∀ s : Side, (cde d.k d.u s i (d.b.actual d.k d.i)).Prefix (d.b.arm d.j s) ∧
      (cde d.k d.u s i (d.b.actual d.k d.i)).finish ∉ pt '' points (ratW (univ : Set ℂ) i).1) :
    Bdg d.K d.z d.u (d.b.walls d.i) d.g := by
  refine ⟨d.b.actual d.k d.i, rfl, fun s => ⟨N63_1Fin.arm d s, ?_, ?_⟩⟩
  · rw [show tgt (dual d.K) d.z d.u (d.b.walls d.i) = d.q from (q_tgt hc S).symm]; rfl
  obtain ⟨htr, hst, p', hp', hn, hpre⟩ := bank_pre (s := s) hc S R X hA hZ (hf s)
  set A := N63_1Fin.arm d s with hAd
  have mA : ∀ r ∈ I, A.run r ∈ closure half := fun r hr => htr ⟨r, hr, rfl⟩
  obtain ⟨h1, h2⟩ := N63_7Fin.hit (c := A) isClosed_frontier hp' (N57_2Fin.fr_iff.2 ⟨mA p' hp', hn⟩)
  have hpI : A.firstTime fro ∈ I := N4_1.firstTime_mem _ _
  have hs : A.run 0 ∈ half := by rw [hst]; exact N57_2Fin.out_zero_half S.q_mem
  refine ⟨hpI.1.lt_of_ne fun h => (N57_2Fin.fr_iff.1 h2).2 (by rw [← h]; exact hs), h2, fun y hy => ?_⟩
  have hyI : y ∈ I := ⟨hy.1, hy.2.le.trans hpI.2⟩
  have hT : (A.part 0 y).trace = A.run '' Icc 0 y := N15_1.trace_part _ le_rfl hyI.1 hyI.2
  have hup : (A.part 0 y).trace ⊆ half := by
    rw [hT]; rintro _ ⟨r, hr, rfl⟩
    have hrI : r ∈ I := ⟨hr.1, hr.2.trans hyI.2⟩
    by_contra h
    exact absurd (N4_1.firstTime_le hrI (N57_2Fin.fr_iff.2 ⟨mA r hrI, h⟩)) (not_le.2 (hr.2.trans_lt hy.2))
  refine ⟨hup, ?_⟩
  -- the part of the bank in the plane
  have hoc := N63_1Fin.outC_cont X
  have hmt : ((A.part 0 y).map d.outC).trace = d.outC '' (A.part 0 y).trace :=
    N6_4Fin.trace_map_on isClosed_closure.isCompact (hup.trans subset_closure) hoc
  have hsub : d.outC '' (A.part 0 y).trace ⊆ onSphere (d.C.window d.z) := by
    rintro _ ⟨x, hx, rfl⟩; exact N63_1Fin.outC_mem X (hup hx)
  set K' : Set ℂ := {w | pt w ∈ d.outC '' (A.part 0 y).trace} with hK'
  have eK : pt '' K' = d.outC '' (A.part 0 y).trace := by
    ext x; constructor
    · rintro ⟨w, hw, rfl⟩; exact hw
    · intro hx; obtain ⟨w, -, rfl⟩ := hsub hx; exact ⟨w, hx, rfl⟩
  have hi := (OnePoint.isOpenEmbedding_coe (X := ℂ)).isInducing
  have hoc' := hoc.mono (hup.trans subset_closure)
  have cK : IsCompact K' := hi.isCompact_iff.2 (by
    show IsCompact (pt '' K'); rw [eK]; exact (N4_1.isCompact_trace _).image_of_continuousOn hoc')
  have uK : d.u ∈ K' := by
    show pt d.u ∈ d.outC '' (A.part 0 y).trace
    rw [← over_zero S, ← hst]; exact mem_image_of_mem _ (by rw [hT]; exact ⟨0, ⟨le_rfl, hyI.1⟩, rfl⟩)
  have pK : IsPreconnected K' := hi.isPreconnected_image.1 (by
    show IsPreconnected (pt '' K'); rw [eK, hT]
    exact (isPreconnected_Icc.image _ (N17_2Window.continuous_run A).continuousOn).image _ (hT ▸ hoc'))
  obtain ⟨i, i1, i2⟩ := (ratW_basis (univ : Set ℂ)).ex K' (points (d.C.window d.z)) cK ⟨⟨_, uK⟩, pK⟩ (d.C.window d.z).isOpen
    (fun w hw => by obtain ⟨v, hv, e⟩ := hsub hw; exact OnePoint.coe_injective e ▸ hv) (subset_univ _)
  obtain ⟨c1, c2⟩ := hC i (i1 uK) s
  refine ⟨i, i1 uK, i2, prefix_inside (O := pt '' points (ratW (univ : Set ℂ) i).1) ?_ c1 ?_ c2⟩
  · refine StrongMarkov.prefix_trans ?_ hpre
    exact N11_1Rep.prefix_map (StrongMarkov.prefix_part hyI hp' (hy.2.le.trans h1)) (hoc.mono ((N63_7Fin.trace_begin hp').trans htr))
  · show ((A.part 0 y).map d.outC).trace ⊆ _
    rw [hmt, ← eK]; exact image_mono i1

end IGBlueprint.Lib.N50_2Fin
