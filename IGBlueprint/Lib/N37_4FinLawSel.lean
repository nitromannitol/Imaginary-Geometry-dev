import IGBlueprint.Lib.N37_4FinLawPkt
import IGBlueprint.Lib.N37_4FinLawGat
import IGBlueprint.Lib.N37_4FinLawDefs
import IGBlueprint.Lib.N37_4FinGrpLcs
import IGBlueprint.Lib.N37_4FinFld

/-!
# Node 37.4: the step `SealStep`

A face with holes which has a closing is a pocket of the first ray, with a sealed lens. The event that the field in the lens, off a compact
set which contains the holes, is in `Γ s` depends on the field in the face only. `seal_pos`: this event has positive probability, because
some member of a countable group of smooth changes of the field, moved into the face, brings the field into it. `seal_leaves`: on this event
the second ray crosses the face, if it visits it. The visit does not depend on the field in the face, and this proves `sealStep`.
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology TopologicalSpace
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N37_4Fin
open IGBlueprint IGBlueprint.Lib LQGMetric LQGMetric.MarkovZB
open IGBlueprint.Lib.N22_1Fin (dirFld dirFld_apply)
open IGBlueprint.Lib.N4_5ZQ (Kc isCompact_Kc)
open IGBlueprint.Lib.N4_5ZR (ob isOpen_ob ob_sub_Kc exists_ob)
open IGBlueprint.Lib.N29_5Fin (pk pk_injective packed_eq)
open IGBlueprint.Lib.N29_7Fin (Fine LiftOK)
open IGBlueprint.Lib.N29_8Prop (Twin exists_window)
open IGBlueprint.Lib.N28_4Fin (Pr cw)
open IGBlueprint.Lib.N25_6Fin (Alive posAt)
open IGBlueprint.Lib.N36_2Fin (dl)

/-- Twins in all windows with the property of the gates. -/
def Twd (p : Seed) (U : Window) (θ : Fin 2 → ℝ) (Γ : (s : Sx) → Set (Fld (offK s))) (a q : Ray) (h : Fld U) : Prop :=
  ∀ i j, Pr (cw i) (cw j) → insideCompactly (cw j) U →
    ∃ e B g M, Twin p (θ 0) (θ 1) h a q (cw i) e B g M ∧ GateQ p θ Γ e.sequence B g

section Fibre

variable {p : Seed} {U A : Window} {θ : Fin 2 → ℝ} {a : Ray} {J : Measure (MaxPair U)} {Γ : (s : Sx) → Set (Fld (offK s))}
  {d : SlitFace} {v : ℝ × ℝ} {l : Lens} {T : ℝ} {s : Sx} {V : Set ℂ}

/-- The event of the field in the lens. -/
def GateEvt (p : Seed) (U : Window) (θ : Fin 2 → ℝ) (Γ : (s : Sx) → Set (Fld (offK s))) (l : Lens) (s : Sx) : Set (Fld U) :=
  {h | pull l p (θ 1) (offK s) h ∈ Γ s}

theorem past_exp (hf : N28_2Fin.Fine U a) (hT : T ∈ Alive U a) {u : ℝ} (hu : u ≤ T) : Complex.exp (Ray.logPath U a u) = posAt U a u := by
  have h3 := N28_2Fin.low_alive hT hu
  exact hf.walks.exp_logPath h3 (hf.ne_zero h3)

/-- **The event has positive probability.** -/
theorem seal_pos [IsProbabilityMeasure J] (hU : ZBAdmissible U) (r : Rays U a) (hAU : A ≤ U) (hA : points A = points U \ Ray.rangeAt U 0 a)
    {Md : Fld U} (hG : Gau A J (Prod.snd : MaxPair U → Fld U) Md) (hΓ : ∀ s, MeasurableSet (Γ s))
    (hTw : ∀ᵐ y ∂J, Twd p U θ Γ a y.1 y.2) (hd : d.valid p U a) (hv : d.closes = some v) (hT : T ∈ Alive U a) (h1 : v.1 ≤ T) (h2 : v.2 ≤ T)
    (hs : d.sealed p U a v l) (hL : LiftOK l) {i j : Finset (ℕ × ℕ)} (hij : Pr (cw i) (cw j)) (hj : insideCompactly (cw j) U)
    (hpast : ∀ u ≤ T, Complex.exp (Ray.logPath U a u) ∈ points (cw i)) {F : Set ℂ} (hF : IsCompact F) (hFs : F ⊆ ob s.1.1)
    (hFV : ∀ z ∈ H, z ∉ F → l.project z ∈ points (cw i)) : J {y | y.2 ∈ GateEvt p U θ Γ l s} ≠ 0 := by
  obtain ⟨hlv, -, hsc, -, -, -, -, hinj, hbf, -⟩ := id hs
  have hVU : points (cw i) ⊆ points U := (subset_closure.trans hij.2.2.2.1.2).trans (subset_closure.trans hj.2)
  have hO : points (offK s) ⊆ H := fun z hz => hz.1
  have hOF : ∀ z ∈ points (offK s), z ∉ F := fun z hz h => hz.2 (ob_sub_Kc _ (hFs h))
  have hOV : MapsTo l.project (points (offK s)) (points (cw i)) := fun z hz => hFV z (hO hz) (hOF z hz)
  have hOU : MapsTo l.project (points (offK s)) (points U) := fun z hz => hVU (hOV hz)
  have hdP := proj_diff hlv
  have hiP := proj_inj hL hinj
  have hc := (corr_on hlv p (θ 1)).mono hO
  have hm : Measurable (pull l p (θ 1) (offK s) : Fld U → Fld (offK s)) := pull_measurable (hdP.mono hO) (hiP.mono hO) hc hOU
  have hB : MeasurableSet (GateEvt p U θ Γ l s) := hm (hΓ s)
  have hFi : F ⊆ interior (Kc s.1.1) := hFs.trans (interior_maximal (ob_sub_Kc _) (isOpen_ob _))
  have hsm : ∀ c : ixIn H, tsupport (sm c.1).1 ⊆ H := fun c z hz => by
    obtain ⟨j, hj, h4⟩ := mem_iUnion₂.1 (supp_sm c.1 hz)
    exact c.2 j hj (supp_fam j h4)
  choose ψ hψ1 hψ2 using fun c : ixIn H => exists_dir hdP hiP hF hFi (hsm c)
  have hψA : ∀ c, tsupport (ψ c).1 ⊆ points A := fun c w hw => by
    obtain ⟨z, hz, rfl⟩ := hψ1 c hw
    rw [hA]
    exact ⟨hVU (hFV z hz.1 hz.2), disjoint_left.1 hbf ⟨_, hL.maps hz.1, rfl⟩⟩
  intro hz
  set ν : Measure (Fld U) := J.map Prod.snd with hν
  have hνp : IsProbabilityMeasure ν := (Measure.isProbabilityMeasure_map_iff measurable_snd.aemeasurable).2 inferInstance
  have hGν : Gau A ν (fun T => T) Md := fun φ => by
    rw [hν, integral_map measurable_snd.aemeasurable (N25_6Fin.measurable_cis_apply φ).aestronglyMeasurable]
    exact hG φ
  have hn : ∀ᵐ T ∂ν, T ∉ GateEvt p U θ Γ l s := (ae_map_iff measurable_snd.aemeasurable hB.compl).2 (measure_eq_zero_iff_ae_notMem.1 hz)
  have hn2 : ∀ᵐ T ∂ν, ∀ c, T + dirFld U (ψ c) 1 ∉ GateEvt p U θ Γ l s := ae_all_iff.2 fun c => ae_shift hU hAU hGν (ψ c) (hψA c) 1 hn
  obtain ⟨y, hy1, hy2⟩ := ((ae_of_ae_map measurable_snd.aemeasurable hn2).and hTw).exists
  obtain ⟨e, B, g, M, tw, hQ⟩ := hy2 i j hij hj
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, hbas⟩ := r.sealed_based hd hv (mate_of_twin tw hT hpast) h1 h2 hs
  have hb := based_turn tw.fine (hbas (θ 0))
  obtain ⟨-, c, hcH, h3⟩ := hQ s _ hb (N36_2Fin.scaled_dl.2 hsc)
  refine hy1 ⟨c, hcH⟩ ?_
  show pull l p (θ 1) (offK s) (y.2 + dirFld U (ψ ⟨c, hcH⟩) 1) ∈ Γ s
  have h4 : pull l p (θ 1) (offK s) (y.2 + dirFld U (ψ ⟨c, hcH⟩) 1) = pull l p (θ 1) (offK s) y.2 + dirFld (offK s) (sm c) 1 :=
    pull_add_dir (hdP.mono hO) (hiP.mono hO) hc hOU (fun z hz => hψ2 ⟨c, hcH⟩ z hz) y.2
  rw [h4, pull_twin tw hlv hL hinj hO hOV, ← restrict_add_dir (offK_le s)]
  exact h3

/-- **On the event the second ray leaves the face.** -/
theorem seal_leaves (hex : N22_1Fin.Exhausts U (exhauster U)) {q : Ray} {h : Fld U} (D : Two U a q) (hTw : Twd p U θ Γ a q h)
    (hd : d.valid p U a) (hv : d.closes = some v) (hT : T ∈ Alive U a) (h1 : v.1 ≤ T) (h2 : v.2 ≤ T)
    (hs : d.sealed p U a v l) (hL : LiftOK l) (hle : l.exit ≠ pt 1) {i j : Finset (ℕ × ℕ)} (hij : Pr (cw i) (cw j)) (hj : insideCompactly (cw j) U)
    (hpast : ∀ u ≤ T, Complex.exp (Ray.logPath U a u) ∈ points (cw i)) {F : Set ℂ} (hFs : F ⊆ ob s.1.1)
    (hFV : ∀ z ∈ H, z ∉ F → l.project z ∈ points (cw i))
    (hrim : ∀ x ∈ closure half, x ∉ pt '' F → ∀ w, l.chart x = pt (pk w) → Complex.exp w ∈ points (cw i))
    (hE : Enters U q d.C) (hq : h ∈ GateEvt p U θ Γ l s) : Leaves U q d.C := by
  obtain ⟨hlv, -, hsc, -, hen, hen0, hexl, hinj, -, -⟩ := id hs
  have hO : points (offK s) ⊆ H := fun z hz => hz.1
  have hOV : MapsTo l.project (points (offK s)) (points (cw i)) := fun z hz => hFV z (hO hz) fun h => hz.2 (ob_sub_Kc _ (hFs h))
  obtain ⟨L₂, hL₂U, hL₂, hpq⟩ : ∃ L₂ ⊆ points U, IsCompact L₂ ∧ (l.entry = pt (-1) ∨
      ∃ σ ∈ Alive U q, (∀ u ≤ σ, Complex.exp (Ray.logPath U q u) ∈ L₂) ∧ l.entry = packed (Ray.logPath U q σ)) := by
    rcases ho : d.opens with _ | u
    · exact ⟨∅, empty_subset _, isCompact_empty, Or.inl (hen0 ho)⟩
    · obtain ⟨σ, hσ, he⟩ := (D.enters_iff hd).1 hE u ho
      obtain ⟨L₂, h3, h4, h5⟩ := past_cpt D.fine D.r.zero hσ
      exact ⟨L₂, h3, h4, Or.inr ⟨σ, hσ, fun u hu => by rw [past_exp D.fine hσ hu]; exact h5 u hu, by rw [hen u ho, he]⟩⟩
  obtain ⟨i', j', hij', hj', hsub⟩ := exists_window hex (hij.2.2.2.1.1.union hL₂)
    (union_subset (hij.2.2.2.1.2.trans (subset_closure.trans hj.2)) hL₂U)
  have hVV : points (cw i) ⊆ points (cw i') := (subset_closure.trans subset_union_left).trans hsub
  obtain ⟨e, B, g, M, tw, hQ⟩ := hTw i' j' hij' hj'
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, hbas⟩ :=
    D.r.sealed_based hd hv (mate_of_twin tw hT fun u hu => hVV (hpast u hu)) h1 h2 hs
  have hb := based_turn tw.fine (hbas (θ 0))
  have h3 := (hQ s _ hb (N36_2Fin.scaled_dl.2 hsc)).1 (by
    rw [← pull_twin tw hlv hL hinj hO fun z hz => hVV (hOV hz)]; exact hq)
  obtain ⟨t, ht, he⟩ := N37_4Fin.Twin.cross_hit tw hb hsc h3
    (fun x hx hxW w hw => hVV (hrim x hx (fun ⟨z, hz, hzx⟩ => hxW ⟨z, s.2.1 (ob_sub_Kc _ (hFs hz)), hzx⟩) w hw))
    (hpq.imp id fun ⟨σ, hσ, h4, h5⟩ => ⟨σ, hσ, fun u hu => hsub (Or.inr (h4 u hu)), h5⟩) hle
  exact (D.leaves_iff hd).2 ⟨v, hv, t, ht, pk_injective (OnePoint.coe_injective (he.symm.trans hexl))⟩

/-- **The step in one fibre.** -/
theorem seal_fibre {D₀ : Window → SlitFace} {G : (C : Window) → Fld C → Response} (F : Fibre p U a D₀ J G) (hU : ZBAdmissible U)
    (hex : N22_1Fin.Exhausts U (exhauster U)) (r : Rays U a) (hAU : A ≤ U) (hA : points A = points U \ Ray.rangeAt U 0 a)
    {Md : Fld U} (hG : Gau A J (Prod.snd : MaxPair U → Fld U) Md) (hΓ : ∀ s, MeasurableSet (Γ s))
    (hTw : ∀ᵐ y ∂J, Two U a y.1 ∧ Twd p U θ Γ a y.1 y.2) (hd : d.valid p U a) (hc : d.closes ≠ none) (h0 : J {y | Enters U y.1 d.C} ≠ 0) :
    J {y | Enters U y.1 d.C ∧ Leaves U y.1 d.C} ≠ 0 := by
  have := F.prob
  obtain ⟨v, hv⟩ := Option.ne_none_iff_exists'.1 hc
  obtain ⟨⟨hv1, hv2, -⟩, -, l, hs⟩ := hd.2.2.1 v hv
  have hT : max v.1 v.2 ∈ Alive U a := by
    rcases max_choice v.1 v.2 with h | h <;> rw [h]
    · exact hv1
    · exact hv2
  obtain ⟨hL, hle, L₀, hL₀U, hL₀, hpast, hV⟩ := pkt r hd hv hT (le_max_left _ _) (le_max_right _ _) hs
  obtain ⟨i, j, hij, hj, hi⟩ := exists_window hex hL₀ hL₀U
  obtain ⟨K, hKH, hK, hKV, hrim⟩ := hV (points (cw i)) (cw i).isOpen hi
  have hHo : IsOpen H := isOpen_lt continuous_const Complex.continuous_im
  obtain ⟨s₁, h1, h2⟩ := exists_ob hHo hK hKH
  obtain ⟨s₂, h3, h4⟩ := exists_ob hHo (isCompact_Kc s₁) h2
  let s : Sx := ⟨(s₁, s₂), h3, h4⟩
  have hpast' : ∀ u ≤ max v.1 v.2, Complex.exp (Ray.logPath U a u) ∈ points (cw i) := fun u hu => hi (hpast u hu)
  have hpos := seal_pos (s := s) hU r hAU hA hG hΓ (hTw.mono fun _ h => h.2) hd hv hT (le_max_left _ _) (le_max_right _ _) hs hL hij hj hpast'
    hK h1 hKV
  -- the event is an event of the field in the face
  obtain ⟨hlv, -, -, -, -, -, -, hinj, hbf, hCe⟩ := id hs
  have hO : points (offK s) ⊆ H := fun z hz => hz.1
  have hVU : points (cw i) ⊆ points U := (subset_closure.trans hij.2.2.2.1.2).trans (subset_closure.trans hj.2)
  have hOC : MapsTo l.project (points (offK s)) (points d.C) := fun z hz => by
    rw [hCe]
    exact ⟨⟨_, hL.maps (hO hz), rfl⟩, hVU (hKV z (hO hz) fun h => hz.2 (ob_sub_Kc _ (h1 h)))⟩
  have hCU : d.C ≤ U := fun z hz => by
    have h5 : z ∈ points d.C := hz
    rw [hCe] at h5; exact h5.2
  have hdP := (proj_diff hlv).mono hO
  have hiP := (proj_inj hL hinj).mono hO
  have hcc := (corr_on hlv p (θ 1)).mono hO
  have hB' : MeasurableSet {k : Fld d.C | pull l p (θ 1) (offK s) k ∈ Γ s} :=
    (pull_measurable hdP hiP hcc hOC : Measurable (pull l p (θ 1) (offK s) : Fld d.C → Fld (offK s))) (hΓ s)
  have hr : ∀ C, Face U a C → Measurable fun h : Fld U => restrictField C h := fun C hC => by
    refine N2_3R.measurable_restrictField fun z hz => ?_
    obtain ⟨w, -, hw⟩ := hC
    have h5 : z ∈ points C := hz
    rw [hw] at h5
    exact (connectedComponentIn_subset _ _ h5).1
  have h5 := F.indep_enters hr hd.1 hB'
  have h6 : {y : MaxPair U | restrictField d.C y.2 ∈ {k : Fld d.C | pull l p (θ 1) (offK s) k ∈ Γ s}} = {y | y.2 ∈ GateEvt p U θ Γ l s} := by
    ext y
    show pull l p (θ 1) (offK s) (restrictField d.C y.2) ∈ Γ s ↔ pull l p (θ 1) (offK s) y.2 ∈ Γ s
    rw [show pull l p (θ 1) (offK s) y.2 = pull l p (θ 1) (offK s) (restrictField d.C y.2) from pull_restrict hdP hiP hcc hCU hOC y.2]
  rw [h6] at h5
  intro h7
  refine mul_ne_zero h0 hpos (h5.symm.trans ?_)
  refine measure_eq_zero_iff_ae_notMem.2 ?_
  filter_upwards [hTw, measure_eq_zero_iff_ae_notMem.1 h7] with y a1 a2 a3
  exact a2 ⟨a3.1, seal_leaves (s := s) hex a1.1 a1.2 hd hv hT (le_max_left _ _) (le_max_right _ _) hs hL hle hij hj hpast' h1 hKV hrim a3.1 a3.2⟩

end Fibre

/-- **`SealStep`.** A face with holes is crossed with positive probability, once it is reached. -/
theorem sealStep : SealStep := by
  refine @AeLaw.of_can _ ?_
  intro p U θ m Q hstd hd K hK
  have hQ := isProb hd
  have hU : ZBAdmissible U := hd.2.2.1.1.2
  by_cases hav : p.ρ < avoid p.q
  · obtain ⟨hp, hk, -, h0, h01, h1, -⟩ := id hd
    have hθ : (can U p θ).θ = θ := rfl
    rw [hθ] at h0 h01 h1
    have hdf : θ 1 - θ 0 ∈ Ioo 0 (p.r / p.σ) := ⟨by linarith, by linarith⟩
    have hσ : 0 < p.σ := N29_2.seed_sigma_pos hp hk.2
    have hlam : 0 < lam p.q := div_pos Real.pi_pos (Real.sqrt_pos.2 hp.1)
    have hr : (θ 1 - θ 0) * p.σ / lam p.q - 2 < avoid p.q := by
      rw [N29_15Fin.rho_eq hk] at hav
      have h3 : (θ 1 - θ 0) * p.σ / lam p.q < p.r / lam p.q := div_lt_div_of_pos_right ((lt_div_iff₀ hσ).1 hdf.2) hlam
      linarith
    obtain ⟨Γ, hΓ, hQQ⟩ := plane_gate (θ := θ) hp hk.2 hdf hr
    have k1 := fibre_can hK (R := fun z => Twd p U θ Γ z.1 z.2.1 z.2.2) (ae_all_twins (can U p θ) hd hQQ)
    have k2 := fibre_can hK (R := fun z => Two U z.1 z.2.1) ((ae_two (can U p θ) m Q hd).mono fun _ h => h.1)
    have k3 := ae_of_ae_map measurable_fst.aemeasurable (ae_fibre faceStep passStep measStep fieldStep (localStep passStep) hd hK)
    filter_upwards [k1, k2, k3, ae_gau hd hK, ae_rays (can U p θ) m Q hd, ae_pairs (can U p θ) m Q hd] with z a1 a2 a3 a4 r a6
    obtain ⟨D₀, G, F⟩ := a3
    obtain ⟨-, A, Md, b1, b2, -, b4⟩ := a4
    intro d hdv _ hc hE
    exact seal_fibre F hU (a6.1 0).1.ex r b1 b2 b4 hΓ (a2.and a1) hdv hc hE
  · filter_upwards [ae_closes_none (can U p θ) hd (not_lt.1 hav)] with z hz d hdv _ hc
    exact absurd (hz d hdv) hc

end IGBlueprint.Lib.N37_4Fin
