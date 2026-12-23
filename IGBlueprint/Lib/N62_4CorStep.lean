import IGBlueprint.Lib.N62_4CorSame
import IGBlueprint.Lib.N6_1Curve

/-! One step of the continuation: two paths that follow each other up to a contact with a genuine bank
follow each other as long as the first one stays in a window attached to that bank. -/

set_option autoImplicit false
noncomputable section

open Set Filter Topology
open scoped NNReal ENNReal

namespace IGBlueprint.Lib.N62_4Cor

open IGBlueprint IGBlueprint.Lib.StrongMarkov IGBlueprint.Lib.N4_6ProperTail
open IGBlueprint.Lib.N4_6ReceiverIndex IGBlueprint.Lib.N4_6ReceiverCharts
open IGBlueprint.Lib.N4_6ReceiverSample IGBlueprint.Lib.N4_6LandingCompare
open IGBlueprint.Lib.N4_6MatchedLanding IGBlueprint.Lib.N4_6RationalWindow
open IGBlueprint.Lib.N4_6PhysicalRun IGBlueprint.Lib.N4_6ClearArc IGBlueprint.Lib.N4_6BankNhd
open IGBlueprint.Lib.N4_6CommonPrefix IGBlueprint.Lib.N4_6PrefixGeom
open IGBlueprint.Lib.PathMeasurable IGBlueprint.Lib.N4_6 IGBlueprint.Lib.N2_8
open IGBlueprint.Lib.N4_6CommonClock IGBlueprint.Lib.N17_2Chart IGBlueprint.Lib.N4_5B

/-- A part of a curve on which the curve is injective is simple. -/
theorem part_simple {c : Curve} {u t : ℝ} (hu : 0 ≤ u) (hut : u < t) (ht : t ≤ 1)
    (hi : InjOn c.run (Icc u t)) : (c.part u t).Simple := by
  have hm (θ : unitInterval) : u + (t - u) * (θ : ℝ) ∈ Icc u t := by
    constructor <;> nlinarith [θ.2.1, θ.2.2]
  let p : RawCurve := ⟨fun θ => c.run (u + (t - u) * θ),
    ((N1_2.continuousOn_run c).mono fun x hx => ⟨hu.trans hx.1, hx.2.trans ht⟩).comp_continuous
      (by fun_prop) hm⟩
  have hp : c.part u t = Curve.ofRaw p := N1_2.ofFun_eq_ofRaw fun θ => rfl
  rw [hp]
  refine simple_ofRaw fun α β h => Subtype.ext ?_
  have h1 := hi (hm α) (hm β) h
  exact mul_left_cancel₀ (sub_ne_zero.2 hut.ne') (add_left_cancel h1)

/-- Two raw curves that differ by an increasing clock change have the same class. -/
theorem ofRaw_eq_of_clock {p p' : RawCurve} {ε : ℝ → ℝ} (hm : StrictMonoOn ε (Icc 0 1))
    (hi : ε '' Icc 0 1 = Icc 0 1) (h : ∀ x ∈ Icc (0 : ℝ) 1, at' p x = at' p' (ε x)) :
    Curve.ofRaw p = Curve.ofRaw p' := by
  have hmem (x : unitInterval) : ε x ∈ Icc (0 : ℝ) 1 := hi ▸ mem_image_of_mem ε x.2
  let ψ : unitInterval → unitInterval := fun x => ⟨ε x, hmem x⟩
  have hψ : StrictMono ψ := fun x y hxy => hm x.2 y.2 hxy
  have hs : Function.Surjective ψ := fun y => by
    obtain ⟨x, hx, hxy⟩ : (y : ℝ) ∈ ε '' Icc 0 1 := by rw [hi]; exact y.2
    exact ⟨⟨x, hx⟩, Subtype.ext hxy⟩
  let o := hψ.orderIsoOfSurjective ψ hs
  have hc : Continuous ψ := o.continuous
  rw [← IGBlueprint.Lib.N6_1.ofRaw_compRaw (f := p') hc hψ.monotone (map_bot o) (map_top o)]
  congr 1
  ext x
  have := h x x.2
  unfold at' at this
  rw [projIcc_of_mem zero_le_one x.2, projIcc_of_mem zero_le_one (hmem x)] at this
  exact this

theorem follow {C : Cap} (hC : C.valid) {A B : BankView} {k v : ℝ} {s : Side}
    (hv : -2 < v) (hA : A.good C v s) (hB : B.good C v s)
    (hangle : ∀ x ∈ Ioo C.l C.r, ∃ l, Tendsto A.a (𝓝[points C.inside] (x : ℂ)) (𝓝 l) ∧
      Tendsto B.a (𝓝[points C.inside] (x : ℂ)) (𝓝 l))
    (D : ∀ i : DiskIndex C, DiskCharts C A i) (D' : ∀ i : DiskIndex C, DiskCharts C B i)
    (R : ∀ i : ChartIndex C, ReceiverCharts C A A.w i (D i.1))
    (T : ∀ i : ChartIndex C, ReceiverCharts C B B.w i (D' i.1))
    (G : ReferenceGraphs)
    {a b : Stage} {h h' : HField}
    (hsa : BankSample R G k v s a h) (hsb : BankSample T G k v s b h')
    (hfield : A.read C k h = B.read C k h')
    {Φ Γ : SphereMap} {S : Region} (hΦ : InjOn Φ S) (hΓ : InjOn Γ S) {E : SphereMap}
    (hE : MapsTo E (closure (onSphere C.inside)) S)
    (hAE : EqOn A.f (Φ ∘ E) (closure (onSphere C.inside)))
    (hBE : EqOn B.f (Γ ∘ E) (closure (onSphere C.inside)))
    {e : ℝ → ℝ} {t q : ℝ} (hS : Same Φ Γ S a.path b.path e t q) (ht : 0 < t) (ht1 : t < 1) (hq1 : q < 1)
    {x : ℝ} (hx : x ∈ Ioo C.l C.r) (hat : a.path.run t = A.f (realPt x))
    (j : WindowIndex C) (hxO : realPt x ∈ rationalNeighborhood j.1)
    (hVeq : points C.inside ∩ pt ⁻¹' rationalNeighborhood j.1 = rationalWindow j.1)
    (hbase : ∀ y : ℝ, realPt y ∈ rationalNeighborhood j.1 → y ∈ Ioo C.l C.r)
    {d : ℝ} (htd : t < d) (hd1 : d < 1)
    (hobs : ∀ τ ∈ Icc t d, a.path.run τ ∈ A.neighborhood C ∧
      InverseOn A.f (closure (onSphere C.inside)) (a.path.run τ) ∈ rationalNeighborhood j.1) :
    ∀ s' ∈ Ico t d, ∃ e' q', q' < 1 ∧ Same Φ Γ S a.path b.path e' s' q' := by
  obtain ⟨ha, hWa, ha0, hla, hSA, -⟩ := id hsa
  obtain ⟨hb, hWb, hb0, hlb, hSB, -⟩ := id hsb
  obtain ⟨he0, heq, hq0⟩ := hS.zero ht.le
  have hiA := injOn_run_before_end ha hWa ha0 hla hSA
  have hiB := injOn_run_before_end hb hWb hb0 hlb hSB
  have hxK := IGBlueprint.Lib.N4_1.realPt_mem_closure hC (Ioo_subset_Icc_self hx)
  have hLa := clock_raw_pos_alive ha hWa ha0 hla
  have hLb := clock_raw_pos_alive hb hWb hb0 hlb
  -- transfer of a point seen by the first path to the second one
  have transfer (τ : ℝ) (hτ : τ ∈ Icc 0 t) (z : Sph) (hz : z ∈ closure (onSphere C.inside))
      (he : a.path.run τ = A.f z) : b.path.run (e τ) = B.f z := by
    obtain ⟨p, hp, hp1, hp2⟩ := hS.2.2 τ hτ
    have : p = E z := hΦ hp (hE hz) (by rw [← hp1, he, hAE hz]; rfl)
    rw [hp2, this, hBE hz]; rfl
  have transfer' (τ : ℝ) (hτ : τ ∈ Icc 0 t) (z : Sph) (hz : z ∈ closure (onSphere C.inside))
      (he : b.path.run (e τ) = B.f z) : a.path.run τ = A.f z := by
    obtain ⟨p, hp, hp1, hp2⟩ := hS.2.2 τ hτ
    have : p = E z := hΓ hp (hE hz) (by rw [← hp2, he, hBE hz]; rfl)
    rw [hp1, this, hAE hz]; rfl
  have htI : t ∈ Icc 0 t := ⟨ht.le, le_rfl⟩
  have hbq : b.path.run q = B.f (realPt x) := heq ▸ transfer t htI _ hxK hat
  have htraceA : a.path.trace ⊆ closure half := by
    rw [path_eq_raw (good_of_generated ha)]; exact N3_2.trace_raw ha
  have htraceB : b.path.trace ⊆ closure half := by
    rw [path_eq_raw (good_of_generated hb)]; exact N3_2.trace_raw hb
  -- an incoming arc inside the cap
  obtain ⟨u, hu0, hut, hsubA⟩ : ∃ u, 0 ≤ u ∧ u < t ∧ a.path.run '' Icc u t ⊆ A.neighborhood C := by
    obtain ⟨U, hU, hxU, hUn⟩ := relative_nhd hC hA hx
    have hc : ContinuousWithinAt a.path.run (Icc 0 t) t :=
      ((N1_2.continuousOn_run a.path).mono (Icc_subset_Icc_right ht1.le)) t htI
    have hev := hc.tendsto.eventually (hU.mem_nhds (hat ▸ hxU))
    obtain ⟨δ, hδ, hδU⟩ := Metric.eventually_nhds_iff.1 (eventually_nhdsWithin_iff.1 hev)
    refine ⟨max 0 (t - δ / 2), le_max_left _ _, max_lt ht (by linarith), ?_⟩
    rintro _ ⟨τ, hτ, rfl⟩
    have h0 : 0 ≤ τ := (le_max_left _ _).trans hτ.1
    have h1 : t - δ / 2 ≤ τ := (le_max_right _ _).trans hτ.1
    refine hUn ⟨hδU ?_ ⟨h0, hτ.2⟩, htraceA ⟨τ, ⟨h0, hτ.2.trans ht1.le⟩, rfl⟩⟩
    rw [Real.dist_eq, abs_lt]
    constructor <;> linarith [hτ.2]
  have hu : u ∈ Icc 0 t := ⟨hu0, hut.le⟩
  have hru : e u < q := heq ▸ hS.1 hu htI hut
  have hr0 : 0 ≤ e u := he0 ▸ hS.1.monotoneOn ⟨le_rfl, ht.le⟩ hu hu0
  have himg : e '' Icc u t = Icc (e u) q := by
    rw [← heq]
    ext y
    constructor
    · rintro ⟨z, hz, rfl⟩
      have hz' : z ∈ Icc 0 t := ⟨hu0.trans hz.1, hz.2⟩
      exact ⟨hS.1.monotoneOn hu hz' hz.1, hS.1.monotoneOn hz' htI hz.2⟩
    · intro hy
      obtain ⟨z, hz, rfl⟩ : y ∈ e '' Icc 0 t := hS.2.1 ▸ ⟨hr0.trans hy.1, heq ▸ hy.2⟩
      exact ⟨z, ⟨(hS.1.le_iff_le hu hz).1 hy.1, hz.2⟩, rfl⟩
  have hsubB : b.path.run '' Icc (e u) q ⊆ B.neighborhood C := by
    rw [← himg]
    rintro _ ⟨_, ⟨τ, hτ, rfl⟩, rfl⟩
    obtain ⟨z, hz, hze⟩ := hsubA ⟨τ, hτ, rfl⟩
    exact ⟨z, hz, (transfer τ ⟨hu0.trans hτ.1, hτ.2⟩ z hz hze.symm).symm⟩
  have hIA : Icc u t ⊆ Ico 0 1 := fun z hz => ⟨hu0.trans hz.1, hz.2.trans_lt ht1⟩
  have hIB : Icc (e u) q ⊆ Ico 0 1 := fun z hz => ⟨hr0.trans hz.1, hz.2.trans_lt hq1⟩
  have hclA : A.clear C a.path u t x := by
    refine ⟨hu0, hut, ht1, hat, hsubA, ?_, part_simple hu0 hut ht1.le (hiA.mono hIA)⟩
    rintro ⟨z, hz, hze⟩
    have := hiA ⟨hz.1, hz.2.trans_lt (hut.trans ht1)⟩ ⟨ht.le, ht1⟩ (hze.trans hat.symm)
    exact (hz.2.trans_lt hut).ne this
  have hclB : B.clear C b.path (e u) q x := by
    refine ⟨hr0, hru, hq1, hbq, hsubB, ?_, part_simple hr0 hru hq1.le (hiB.mono hIB)⟩
    rintro ⟨z, hz, hze⟩
    have := hiB ⟨hz.1, hz.2.trans_lt (hru.trans hq1)⟩ ⟨hq0, hq1⟩ (hze.trans hbq.symm)
    exact (hz.2.trans_lt hru).ne this
  -- the two incoming arcs are one curve in the cap
  have hpiece : A.piece C a.path u t = B.piece C b.path (e u) q := by
    obtain ⟨p, hp, -, hpr⟩ := bank_piece_raw hA hclA (hiA.mono hIA)
    obtain ⟨p', hp', -, hpr'⟩ := bank_piece_raw hB hclB (hiB.mono hIB)
    rw [hp, hp']
    have htu : 0 < t - u := sub_pos.2 hut
    have hqr : 0 < q - e u := sub_pos.2 hru
    have hin {θ : ℝ} (hθ : θ ∈ Icc (0 : ℝ) 1) : u + (t - u) * θ ∈ Icc u t := by
      constructor <;> nlinarith [hθ.1, hθ.2]
    have hin' {θ : ℝ} (hθ : θ ∈ Icc (0 : ℝ) 1) : u + (t - u) * θ ∈ Icc 0 t :=
      ⟨hu0.trans (hin hθ).1, (hin hθ).2⟩
    refine ofRaw_eq_of_clock (ε := fun θ => (e (u + (t - u) * θ) - e u) / (q - e u)) ?_ ?_ ?_
    · intro x hx y hy hxy
      exact div_lt_div_of_pos_right (sub_lt_sub_right (hS.1 (hin' hx) (hin' hy) (by nlinarith)) _) hqr
    · ext y
      constructor
      · rintro ⟨θ, hθ, rfl⟩
        have h1 : e (u + (t - u) * θ) ∈ Icc (e u) q := himg ▸ mem_image_of_mem e (hin hθ)
        exact ⟨div_nonneg (sub_nonneg.2 h1.1) hqr.le, (div_le_one hqr).2 (by linarith [h1.2])⟩
      · intro hy
        obtain ⟨z, hz, hze⟩ : e u + (q - e u) * y ∈ e '' Icc u t := by
          rw [himg]; constructor <;> nlinarith [hy.1, hy.2]
        refine ⟨(z - u) / (t - u), ⟨div_nonneg (sub_nonneg.2 hz.1) htu.le,
          (div_le_one htu).2 (by linarith [hz.2])⟩, ?_⟩
        show (e (u + (t - u) * ((z - u) / (t - u))) - e u) / (q - e u) = y
        rw [mul_div_cancel₀ _ htu.ne', add_sub_cancel, hze, add_sub_cancel_left, mul_div_cancel_left₀ _ hqr.ne']
    · intro θ hθ
      have h1 : e (u + (t - u) * θ) ∈ Icc (e u) q := himg ▸ mem_image_of_mem e (hin hθ)
      have h2 : (e (u + (t - u) * θ) - e u) / (q - e u) ∈ Icc (0 : ℝ) 1 :=
        ⟨div_nonneg (sub_nonneg.2 h1.1) hqr.le, (div_le_one hqr).2 (by linarith [h1.2])⟩
      unfold at'
      rw [projIcc_of_mem zero_le_one hθ, projIcc_of_mem zero_le_one h2, hpr, hpr']
      show InverseOn A.f _ (a.path.run (u + (t - u) * θ)) =
        InverseOn B.f _ (b.path.run (e u + (q - e u) * ((e (u + (t - u) * θ) - e u) / (q - e u))))
      rw [mul_div_cancel₀ _ hqr.ne', add_sub_cancel]
      obtain ⟨z, hz, hze⟩ := hsubA ⟨_, hin hθ, rfl⟩
      rw [transfer _ (hin' hθ) z hz hze.symm, ← hze, inverse_left hA hz, inverse_left hB hz]
  -- a common landing just before the contact
  obtain ⟨O, hO, hxO', hland⟩ := exists_matched_landing_with_tail hC hA hB hx ha hb hWa hWb
    ha0 hb0 hla hlb hSA hSB hclA hclB hpiece
  obtain ⟨y, hy, hyj, a₀, b₀, ha₀, hb₀, hAt, hBt, htu, htv, -, hobsA, hobsB⟩ :=
    hland (rationalNeighborhood j.1) (rationalNeighborhood_open j.1) hxO
  have hyK := IGBlueprint.Lib.N4_1.realPt_mem_closure hC (Ioo_subset_Icc_self hy)
  have hca : cl a a₀ ∈ Icc 0 t := ⟨(cl_mem a a₀).1, htu⟩
  have hcb1 : cl b b₀ < 1 := htv.trans_lt hq1
  have heca : e (cl a a₀) ∈ Icc 0 q := hS.2.1 ▸ mem_image_of_mem e hca
  have hcab : e (cl a a₀) = cl b b₀ := by
    refine hiB ⟨heca.1, heca.2.trans_lt hq1⟩ ⟨(cl_mem b b₀).1, hcb1⟩ ?_
    rw [transfer _ hca _ hyK ((N4_6ClockAlive.run_cl_eq ha hLa a₀).trans hAt),
      N4_6ClockAlive.run_cl_eq hb hLb, hBt]
  have hpast : ∀ z ∈ rationalNeighborhood j.1 ∩ closure (onSphere C.inside),
      A.f z ∈ (a.segment a₀).trace ↔ B.f z ∈ (b.segment b₀).trace := by
    intro z hz
    rw [segment_eq_part_alive ha hLa, segment_eq_part_alive hb hLb,
      N15_1.trace_part _ le_rfl hca.1 (hca.2.trans ht1.le),
      N15_1.trace_part _ le_rfl (cl_mem b b₀).1 hcb1.le, ← hcab,
      ← image_Icc_of_strict hS.1 hS.2.1 hca]
    constructor
    · rintro ⟨τ, hτ, hτe⟩
      exact ⟨e τ, mem_image_of_mem e hτ, transfer τ ⟨hτ.1, hτ.2.trans hca.2⟩ z hz.2 hτe⟩
    · rintro ⟨_, ⟨τ, hτ, rfl⟩, hτe⟩
      exact ⟨τ, hτ, transfer' τ ⟨hτ.1, hτ.2.trans hca.2⟩ z hz.2 hτe⟩
  obtain ⟨e₁, hqe, he1, heobs⟩ :=
    exists_continuation_in_open hC hB hx htraceB hclB (rationalNeighborhood_open j.1) hxO
  have hAobs (τ : ℝ) (hτ : τ ∈ Icc (cl a a₀) d) : a.path.run τ ∈ A.neighborhood C ∧
      InverseOn A.f (closure (onSphere C.inside)) (a.path.run τ) ∈ rationalNeighborhood j.1 := by
    rcases le_total τ t with hh | hh
    · exact ⟨(hobsA τ ⟨hτ.1, hh⟩).1, (hobsA τ ⟨hτ.1, hh⟩).2.1.2⟩
    · exact hobs τ ⟨hh, hτ.2⟩
  have hBobs (τ : ℝ) (hτ : τ ∈ Icc (cl b b₀) e₁) : b.path.run τ ∈ B.neighborhood C ∧
      InverseOn B.f (closure (onSphere C.inside)) (b.path.run τ) ∈ rationalNeighborhood j.1 := by
    rcases le_total τ q with hh | hh
    · exact ⟨(hobsB τ ⟨hτ.1, hh⟩).1, (hobsB τ ⟨hτ.1, hh⟩).2.1.2⟩
    · exact ⟨(heobs τ ⟨hh, hτ.2⟩).1, (heobs τ ⟨hh, hτ.2⟩).2.1⟩
  obtain ⟨d', hd', e₂, he₂, hdIn, heIn, hpc⟩ := compare_landing_pieces hC hv hA hB hangle D D' R T G
    hsa hsb hfield hy j hyj.2 hVeq hbase ha₀ hb₀ hAt hBt hpast (htu.trans_lt htd) hd1
    (htv.trans_lt hqe) he1 hAobs hBobs
  have hcd : cl a a₀ < d' := (htu.trans_lt htd).trans_le hd'.1
  have hce : cl b b₀ < e₂ := (htv.trans_lt hqe).trans_le he₂.1
  obtain ⟨p, hp, hpr⟩ := bank_piece_raw_cont hA hcd.le hdIn
  obtain ⟨p', hp', hpr'⟩ := bank_piece_raw_cont hB hce.le heIn
  have hpi := raw_bank_proper_inj hA hcd hdIn
    (hiA.mono (show Ico (cl a a₀) d' ⊆ Ico (0 : ℝ) 1 from fun z hz => ⟨hca.1.trans hz.1, hz.2.trans_le hd'.2⟩)) hpr
  have hpi' := raw_bank_proper_inj hB hce heIn
    (hiB.mono (show Ico (cl b b₀) e₂ ⊆ Ico (0 : ℝ) 1 from fun z hz => ⟨(cl_mem b b₀).1.trans hz.1, hz.2.trans_le he₂.2⟩)) hpr'
  have hS' : Same Φ Γ S a.path b.path e (cl a a₀) (cl b b₀) := hcab ▸ hS.mono hca
  have hin (l m θ : ℝ) (hlm : l < m) (hθ : θ ∈ Icc (0 : ℝ) 1) : l + (m - l) * θ ∈ Icc l m := by
    constructor <;> nlinarith [hθ.1, hθ.2]
  intro s' hs'
  obtain ⟨e', q', -, hq', hfin⟩ := hS'.glue hca.1 hcd hce (hp.symm.trans (hpc.trans hp')) hpi hpi'
    (g := E) (fun θ hθ => by
      unfold at'
      rw [projIcc_of_mem zero_le_one hθ, hpr]
      have h1 := inverse_spec hA (hdIn ⟨_, hin _ _ θ hcd hθ, rfl⟩)
      exact ⟨hE h1.1, h1.2.symm.trans (hAE h1.1)⟩)
    (fun θ hθ => by
      unfold at'
      rw [projIcc_of_mem zero_le_one hθ, hpr']
      have h1 := inverse_spec hB (heIn ⟨_, hin _ _ θ hce hθ, rfl⟩)
      exact h1.2.symm.trans (hBE h1.1))
    (s := s') ⟨htu.trans hs'.1, hs'.2.trans_le hd'.1⟩
  exact ⟨e', q', hq'.trans_le he₂.2, hfin⟩

end IGBlueprint.Lib.N62_4Cor
