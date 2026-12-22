import IGBlueprint.Lib.N27_5CapDef
import IGBlueprint.Lib.N27_3FinComp

/-!
# Node 27.5: a stretch of a ray in the image of a cap is a stretch of a chord

`inj_twin`: a parametrization of a simple curve which never pauses is injective. `no_pause`: a ray never pauses.
`cap_follow`: a stopped ray which stays after the time `τ` in the image of the inner cap runs through the image
of the matched chord, with one increasing change of time. `send_core`: the reverse of `N43_1Fin.receive_core`.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric
open scoped Real NNReal

namespace IGBlueprint.Lib.N27_5Cap

open IGBlueprint IGBlueprint.Lib.CurveMeas IGBlueprint.Lib.StrongMarkov IGBlueprint.Lib.N43_1Fin
open IGBlueprint.Lib.N22_1Fin (Adm)
open IGBlueprint.Lib.N27_1Fin (CapChart S0 hat hat_up kcap karc kcap_region inest lch phys)
open IGBlueprint.Lib.N27_3Fin (Hp phys_ext phys_injOn phys_cont trace_of_past)
open IGBlueprint.Lib.N27_5Fin (TipX Matched)
open IGBlueprint.Lib.N24_3Fin (F ext Hull hull_trace)
open IGBlueprint.Lib.N28_2Fin (arc)

local notation "I" => unitInterval

/-- A parametrization of a simple curve which never pauses is injective. -/
theorem inj_twin {p p' : RawCurve} (h : Curve.ofRaw p = Curve.ofRaw p') (hp : InjOn (ex p) I)
    (hw : ∀ x ∈ I, ∀ y ∈ I, x < y → ∃ v ∈ Icc x y, ex p' v ≠ ex p' x) : InjOn (ex p') I := by
  have h01 : (0 : ℝ) ∈ I := ⟨le_rfl, zero_le_one⟩
  have h11 : (1 : ℝ) ∈ I := ⟨zero_le_one, le_rfl⟩
  have hL : 0 < Curve.clock p 1 := clock_pos_of_ne (x := 0) (y := 1) fun h1 => zero_ne_one (hp h01 h11 h1)
  have hL' : 0 < Curve.clock p' 1 := by
    obtain ⟨v, -, hv⟩ := hw 0 h01 1 h11 one_pos
    exact clock_pos_of_ne hv
  set e := Curve.ofRaw p with he
  have hr : ∀ x, ex e.rep (phr p x) = ex p x := ex_rep hL
  have hr' : ∀ x, ex e.rep (phr p' x) = ex p' x := by rw [h]; exact ex_rep hL'
  have back : ∀ x ∈ I, ∃ y ∈ I, phr p y = phr p' x := fun x hx => by
    refine exists_phr hL zero_le_one ⟨?_, ?_⟩
    · rw [phr_zero hL, ← phr_zero hL']; exact monotone_phr p' hx.1
    · rw [phr_one hL, ← phr_one hL']; exact monotone_phr p' hx.2
  have key : ∀ x ∈ I, ∀ y ∈ I, x < y → ex p' x ≠ ex p' y := fun x hx y hy hxy hE => by
    obtain ⟨x₁, hx₁, e1⟩ := back x hx
    obtain ⟨y₁, hy₁, e2⟩ := back y hy
    have h3 : x₁ = y₁ := hp hx₁ hy₁ (by rw [← hr, ← hr, e1, e2, hr', hr', hE])
    have h4 : phr p' x = phr p' y := by rw [← e1, ← e2, h3]
    obtain ⟨v, hv, h5⟩ := hw x hx y hy hxy
    refine h5 ?_
    rw [← hr' v, ← hr' x, le_antisymm (h4 ▸ monotone_phr p' hv.2) (monotone_phr p' hv.1)]
  intro x hx y hy hE
  rcases lt_trichotomy x y with h1 | h1 | h1
  exacts [absurd hE (key x hx y hy h1), h1, absurd hE.symm (key y hy x hx h1)]

/-- A ray never pauses: the capacity of the past is the time. -/
theorem no_pause {e : PlaneRay} {T s t : ℝ} (hg : e.geometricTo T) (hst : s < t) (ht : t ≤ T) :
    ∃ v ∈ Icc s t, e.η v ≠ e.η s := by
  by_contra! hc
  have h1 : e.trace t = e.trace s := by
    refine Subset.antisymm ?_ (insert_subset_insert (image_mono (Iic_subset_Iic.2 hst.le)))
    rintro _ (rfl | ⟨v, hv, rfl⟩)
    · exact mem_insert _ _
    · rcases le_total v s with h2 | h2
      · exact mem_insert_of_mem _ ⟨v, h2, rfl⟩
      · rw [hc v ⟨h2, hv⟩]; exact mem_insert_of_mem _ ⟨s, mem_Iic.2 le_rfl, rfl⟩
  have h2 := N24_3Fin.capOf_trace hg ht
  rw [h1, N24_3Fin.capOf_trace hg (hst.le.trans ht)] at h2
  exact hst.ne h2

variable {e : PlaneRay} {τ : ℝ} {o : Opening} {G k₀ : ℂ → ℂ} {δ a D : ℝ} {ℓ₁ ℓ₂ ℓ₃ : ℂ → ℂ}

/-- **The ray runs through the image of the chord.** -/
theorem cap_follow {p : Seed} {U V : Window} (X : TipX e τ p V o G k₀ δ ℓ₁ ℓ₂ ℓ₃ a D) {x : ExitPair U}
    (hx : x.1.absolute τ = e.absolute τ) (hA : Adm p V x.1) (hτ : τ < x.1.exitTime V) {w : Curve × HField}
    (hM : Matched e τ p o G k₀ δ ℓ₁ ℓ₂ ℓ₃ a D x w) (hs : w.1.Simple) (h0 : w.1.start = pt 0)
    (hcl : w.1.trace ⊆ closure half) (h1 : w.1.finish = pole) {v : ℝ} (hτv : τ < v)
    (hin : ∀ y ∈ Ioc τ v, ∃ u ∈ kcap a (D/4), x.1.η y = phys (e.trace τ) o (G u)) :
    ∃ σ : ℝ → ℝ, ContinuousOn σ (Icc τ v) ∧ StrictMonoOn σ (Icc τ v) ∧ σ τ = 0 ∧ σ v < 1 ∧
      ∀ y ∈ Ioc τ v, w.1.run (σ y) = pt (value (w.1.run (σ y))) ∧ value (w.1.run (σ y)) ∈ kcap a (D/4) ∧
        x.1.η y = phys (e.trace τ) o (G (value (w.1.run (σ y)))) := by
  set c := w.1 with hc
  set T := x.1.exitTime V with hT
  have hg : x.1.geometricTo T := hA.2.1.1
  have htrE : x.1.trace τ = e.trace τ := trace_of_past hx
  have hUe : x.1.U τ = e.U τ := by
    have := congrArg (fun a : PlaneRay => a.U τ) hx
    simpa [PlaneRay.absolute] using this
  set K := e.trace τ with hKd
  have hK : Hull K := by rw [← htrE]; exact hull_trace hg hτ.le
  have hz : 0 < o.z.im := X.C.hz
  have ha := X.ha
  have hD := X.hD
  have hδ := X.hδ
  have how : o.a.w = -x.1.U τ := by rw [hUe, X.w]; rfl
  -- the two raw curves
  obtain ⟨L, hL0, hLT, p', hp', hp'v⟩ := edge_raw hg hτ hz how X.nst.valid (V := V) hA.1.1
    (by rw [htrE]; exact X.maps)
  rw [htrE] at hp'v
  have hfin : ∀ s ∈ Ico (0 : ℝ) 1, ∃ y : ℂ, 0 ≤ y.im ∧ c.run s = pt y := fun s hs' => by
    have h2 : c.run s ≠ pole := fun h3 => hs'.2.ne
      (hs ⟨hs'.1, hs'.2.le⟩ ⟨zero_le_one, le_rfl⟩ (h3.trans h1.symm))
    obtain ⟨y, hy⟩ := OnePoint.ne_infty_iff_exists.1 h2
    refine ⟨y, ?_, hy.symm⟩
    have h3 : c.run s ∈ closure half := hcl ⟨s, ⟨hs'.1, hs'.2.le⟩, rfl⟩
    rw [← hy] at h3
    have h4 : y ∈ closure H := by
      have h5 := (OnePoint.isOpenEmbedding_coe (X := ℂ)).isInducing.closure_eq_preimage_closure_image H
      rw [h5]; exact h3
    rwa [show H = {z : ℂ | 0 < z.im} from rfl, Complex.closure_setOfPred_lt_im] at h4
  obtain ⟨b, hb0, hb1, hb2⟩ : ∃ b : ℝ, 0 < b ∧ b < 1 ∧ value (c.run b) ∉ closure (kcap a (D / 4)) := by
    have h2 : (pt '' closure (kcap a (D / 4)))ᶜ ∈ 𝓝 (c.run 1) := by
      have h3 : IsCompact (pt '' closure (kcap a (D / 4))) :=
        (kcap_region (h := a) (d := D / 4) ha (by linarith)).cpt.image OnePoint.continuous_coe
      refine h3.isClosed.isOpen_compl.mem_nhds ?_
      rw [show c.run 1 = pole from h1]
      rintro ⟨y, -, hy⟩
      exact OnePoint.coe_ne_infty y hy
    have h4 := (N17_2Window.continuous_run c).continuousAt (x := 1) h2
    obtain ⟨ε, hε, h5⟩ := Metric.mem_nhds_iff.1 h4
    refine ⟨max (1 / 2) (1 - ε / 2), lt_max_of_lt_left (by norm_num),
      max_lt (by norm_num) (by linarith), fun h6 => ?_⟩
    set b := max (1 / 2 : ℝ) (1 - ε / 2) with hb
    have hb01 : b ∈ Ico (0 : ℝ) 1 := ⟨(by norm_num : (0 : ℝ) ≤ 1 / 2).trans (le_max_left _ _),
      max_lt (by norm_num) (by linarith)⟩
    have h7 : b ∈ ball (1 : ℝ) ε := by
      rw [Metric.mem_ball, Real.dist_eq, abs_lt]
      constructor <;> linarith [le_max_right (1 / 2 : ℝ) (1 - ε / 2), hb01.2]
    refine h5 h7 ⟨_, h6, ?_⟩
    obtain ⟨y, -, hy⟩ := hfin b hb01
    rw [hy]; rfl
  obtain ⟨T', hT', hTE, hTin, q, hq, hqv⟩ := seg_raw X.C.chart ha hD hδ X.launch h0 ⟨hb0, hb1.le⟩
    (fun s hs' => hfin s ⟨hs'.1, hs'.2.trans_lt hb1⟩) hb2
  have hT0 := hT'.1
  have hT1 : T' < 1 := hT'.2.trans hb1
  -- the chord on `[0, T']`
  have hmT : ∀ u ∈ I, T' * u ∈ Icc 0 T' := fun u hu =>
    ⟨mul_nonneg hT0.le hu.1, mul_le_of_le_one_right hT0.le hu.2⟩
  have hcr : ∀ s ∈ Icc 0 T', c.run s = pt (value (c.run s)) ∧ 0 ≤ (value (c.run s)).im := fun s hs' => by
    obtain ⟨y, hy0, hy⟩ := hfin s ⟨hs'.1, hs'.2.trans_lt hT1⟩
    rw [hy]; exact ⟨rfl, hy0⟩
  have hS0 : ∀ s ∈ Icc 0 T', value (c.run s) ∈ S0 δ := fun s hs' =>
    X.C.chart.dom' (kcap_region (h := a) (d := D / 4) ha (by linarith)) (by linarith) (by linarith) (hTin s hs')
  set β : ℝ → ℂ := fun u => hat G k₀ (value (c.run (T' * u))) with hβ
  have hqx : ∀ u ∈ I, ex q u = pt (β u) := fun u hu => by rw [ex_of_mem q hu]; exact hqv _
  have hβi : InjOn β I := fun u hu u' hu' he => by
    have h2 := X.C.chart.injS0 (hS0 _ (hmT u hu)) (hS0 _ (hmT u' hu')) he
    have h3 : c.run (T' * u) = c.run (T' * u') := by
      rw [(hcr _ (hmT u hu)).1, (hcr _ (hmT u' hu')).1, h2]
    exact mul_left_cancel₀ hT0.ne' (hs ⟨(hmT u hu).1, (hmT u hu).2.trans hT1.le⟩
      ⟨(hmT u' hu').1, (hmT u' hu').2.trans hT1.le⟩ h3)
  have hqi : InjOn (ex q) I := fun u hu u' hu' he => by
    rw [hqx u hu, hqx u' hu'] at he
    exact hβi hu hu' (OnePoint.coe_injective he)
  have hqq : Curve.ofRaw q = Curve.ofRaw p' := hq.symm.trans (hM.1.symm.trans hp')
  -- the ray in the chart
  choose! ζ hζ using fun u (hu : u ∈ I) => (show ∃ ζ : ℂ, ex p' u = pt ζ ∧ phys K o ζ = x.1.η (τ + L * u) by
    obtain ⟨ζ, h2, -, h3⟩ := hp'v ⟨u, hu⟩
    exact ⟨ζ, by rw [ex_of_mem p' hu]; exact h2, h3⟩)
  have hp'i : InjOn (ex p') I := by
    refine inj_twin hqq hqi fun u hu u' hu' huu => ?_
    obtain ⟨y, hy, h2⟩ := no_pause hg (s := τ + L * u) (t := τ + L * u') (by nlinarith)
      (by nlinarith [hu'.2])
    have e0 : y = τ + L * ((y - τ) / L) := by rw [mul_div_cancel₀ _ hL0.ne']; ring
    have hy' : (y - τ) / L ∈ Icc u u' :=
      ⟨by rw [le_div_iff₀ hL0]; linarith [hy.1], by rw [div_le_iff₀ hL0]; linarith [hy.2]⟩
    have hyI : (y - τ) / L ∈ I := ⟨hu.1.trans hy'.1, hy'.2.trans hu'.2⟩
    refine ⟨_, hy', fun h3 => h2 ?_⟩
    rw [(hζ _ hyI).1, (hζ u hu).1] at h3
    rw [e0, ← (hζ _ hyI).2, ← (hζ u hu).2, OnePoint.coe_injective h3]
  have hζi : InjOn ζ I := fun u hu u' hu' he => hp'i hu hu' (by rw [(hζ u hu).1, (hζ u' hu').1, he])
  have contI : ∀ (f : RawCurve) (α : ℝ → ℂ), (∀ u ∈ I, ex f u = pt (α u)) → ContinuousOn α I := fun f α h2 => by
    rw [(OnePoint.isOpenEmbedding_coe (X := ℂ)).isInducing.continuousOn_iff]
    exact (continuous_ex f).continuousOn.congr fun u hu => (h2 u hu).symm
  have hran : ∀ z : Sph, (∃ u ∈ I, ex q u = z) ↔ ∃ u ∈ I, ex p' u = z := fun z => by
    have h2 := congrArg Curve.trace hqq
    rw [N19_2.trace_ofRaw, N19_2.trace_ofRaw] at h2
    have h3 : ∀ f : RawCurve, z ∈ range f ↔ ∃ u ∈ I, ex f u = z := fun f =>
      ⟨fun ⟨u, hu⟩ => ⟨u, u.2, by rw [ex_coe]; exact hu⟩, fun ⟨u, hu, h4⟩ =>
        ⟨⟨u, hu⟩, by rw [← ex_of_mem f hu]; exact h4⟩⟩
    rw [← h3, ← h3, h2]
  have h0I : (0 : ℝ) ∈ I := ⟨le_rfl, zero_le_one⟩
  have h1I : (1 : ℝ) ∈ I := ⟨zero_le_one, le_rfl⟩
  have hst : ζ 0 = β 0 := by
    have h2 := congrArg Curve.start hqq
    rw [N4_3Rep.start_ofRaw, N4_3Rep.start_ofRaw] at h2
    refine OnePoint.coe_injective ((hζ 0 h0I).1.symm.trans (Eq.trans ?_ (hqx 0 h0I)))
    rw [ex_of_mem p' h0I, ex_of_mem q h0I]; exact h2.symm
  obtain ⟨v', hv', ρ, hρc, hρm, hρ0, hρ1, hρp⟩ := N27_3Fin.follow_of_image one_pos
    (contI p' ζ fun u hu => (hζ u hu).1) hζi (contI q β hqx) hβi hst fun u hu => by
      obtain ⟨u', hu', h2⟩ := (hran (ex p' u)).2 ⟨u, hu, rfl⟩
      rw [hqx u' hu', (hζ u hu).1] at h2
      exact ⟨u', hu', OnePoint.coe_injective h2⟩
  have hρI : ∀ u ∈ I, ρ u ∈ I := fun u hu =>
    ⟨hρ0 ▸ hρm.monotoneOn h0I hu hu.1, (hρm.monotoneOn hu h1I hu.2).trans (hρ1 ▸ hv'.2)⟩
  have hρ1' : ρ 1 = 1 := by
    obtain ⟨u, hu, h2⟩ := (hran (ex q 1)).1 ⟨1, h1I, rfl⟩
    rw [hqx 1 h1I, (hζ u hu).1] at h2
    have h3 : ρ u = 1 := hβi (hρI u hu) h1I ((hρp u hu).trans (OnePoint.coe_injective h2))
    exact le_antisymm (hρI 1 h1I).2 (h3.symm.le.trans (hρm.monotoneOn hu h1I hu.2))
  -- a point of the ray in the image of the cap is the image of its point on the chord
  have hGH : ∀ u ∈ H, G u ∈ Hp o := fun u hu => ⟨X.C.chart.maps hu, fun h2 => X.C.ne u hu (by
    rw [mem_singleton_iff] at h2; rw [h2]; exact N24_1Fin.f_center)⟩
  have key : ∀ u ∈ I, τ + L * u ∈ Ioc τ v → value (c.run (T' * ρ u)) ∈ kcap a (D / 4) ∧
      x.1.η (τ + L * u) = phys K o (G (value (c.run (T' * ρ u)))) := fun u hu hy => by
    obtain ⟨u', hu', h2⟩ := hin _ hy
    have hu'H : u' ∈ H := hu'.1
    have hm := hmT _ (hρI u hu)
    have h3 : x.1.η (τ + L * u) = phys K o (hat G k₀ (value (c.run (T' * ρ u)))) := by
      rw [← (hζ u hu).2, ← hρp u hu]
    set y := value (c.run (T' * ρ u)) with hyd
    have hyH : 0 < y.im := by
      rcases (hcr _ hm).2.eq_or_lt with h4 | h4
      · exfalso
        have h5 : y ∈ ball (0 : ℂ) δ := (hS0 _ hm).resolve_left fun h => (ne_of_lt (show 0 < y.im from h)) h4
        have h6 : (hat G k₀ y).im = 0 := by
          rw [X.C.chart.hat_ball h5]
          exact X.C.chart.flat.real y (by rw [Complex.ofReal_zero]; exact h5) h4.symm
        have h7 : hat G k₀ y = (((hat G k₀ y).re : ℝ) : ℂ) := Complex.ext rfl (by simpa using h6)
        have h8 : phys K o (hat G k₀ y) ∈ K := by
          rw [h7]; exact hK.F_circle (N24_1Fin.norm_f_real hz _)
        rw [← h3, h2] at h8
        exact Hull.ext_disjoint (phys_ext hK hz (hGH u' hu'H)) h8
      · exact h4
    rw [hat_up hyH] at h3
    have h9 : y = u' := X.C.chart.inj hyH hu'H (phys_injOn hK hz (hGH y hyH) (hGH u' hu'H) (h3.symm.trans h2))
    exact ⟨h9 ▸ hu', h3⟩
  -- the ray is still before the exit from the cap
  have hvL : v < τ + L := by
    by_contra hle
    have h2 := (key 1 h1I ⟨by linarith, by linarith [not_lt.1 hle]⟩).1
    rw [hρ1', mul_one] at h2
    obtain ⟨u, hu, h3⟩ := hTE
    have h4 := N27_1Fin.karc_normSq (h := a) (d := D / 4) ha (by linarith) u
    rw [h3] at h4
    exact absurd h2.2 (not_lt.2 h4.ge)
  have hmap : ∀ y ∈ Icc τ v, (y - τ) / L ∈ I := fun y hy =>
    ⟨div_nonneg (by linarith [hy.1]) hL0.le, (div_le_one hL0).2 (by linarith [hy.2])⟩
  have hback : ∀ y : ℝ, τ + L * ((y - τ) / L) = y := fun y => by rw [mul_div_cancel₀ _ hL0.ne']; ring
  refine ⟨fun y => T' * ρ ((y - τ) / L), ?_, ?_, ?_, ?_, fun y hy => ?_⟩
  · exact continuousOn_const.mul (hρc.comp (by fun_prop) hmap)
  · intro y hy y' hy' hyy
    exact mul_lt_mul_of_pos_left (hρm (hmap y hy) (hmap y' hy')
      (div_lt_div_of_pos_right (by linarith) hL0)) hT0
  · simp [hρ0]
  · exact ((hmT _ (hρI _ (hmap v ⟨hτv.le, le_rfl⟩))).2).trans_lt hT1
  · have hy' : y ∈ Icc τ v := Ioc_subset_Icc_self hy
    have h2 := key _ (hmap y hy') (by rw [hback]; exact hy)
    rw [hback] at h2
    exact ⟨(hcr _ (hmT _ (hρI _ (hmap y hy')))).1, h2⟩

/-- **The reverse of `N43_1Fin.receive_core`**: a stretch of a stopped ray which stays after the time `τ` in the
image of the inner cap is the image of a stretch of the chord. -/
theorem send_core : SendCore := by
  intro e τ o G k₀ δ a D ℓ₁ ℓ₂ ℓ₃ p _ U V z X x hx hA hτ w hM hs h0 hcl h1 r v hr hrv hv hin _ _
  obtain ⟨σ, hσc, hσm, hσ0, hσ1, hσ⟩ := cap_follow X hx hA hτ hM hs h0 hcl h1 (hr.trans hrv) hin
  have hτv := hr.trans hrv
  have mτ : τ ∈ Icc τ v := ⟨le_rfl, hτv.le⟩
  have mr : r ∈ Icc τ v := ⟨hr.le, hrv.le⟩
  have mv : v ∈ Icc τ v := ⟨hτv.le, le_rfl⟩
  have ht0 : 0 < σ r := hσ0 ▸ hσm mτ mr hr
  have htt : σ r < σ v := hσm mr mv hrv
  have hsub : Icc r v ⊆ Icc τ v := Icc_subset_Icc hr.le le_rfl
  have onto : ∀ s ∈ Icc (σ r) (σ v), ∃ y ∈ Icc r v, σ y = s := fun s hs' =>
    intermediate_value_Icc hrv.le (hσc.mono hsub) hs'
  have hcv : ∀ s ∈ Ioc 0 (σ v), w.1.run s = pt (value (w.1.run s)) ∧ value (w.1.run s) ∈ kcap a (D / 4) := by
    intro s hs'
    obtain ⟨y, hy, rfl⟩ := intermediate_value_Icc hτv.le hσc ⟨by rw [hσ0]; exact hs'.1.le, hs'.2⟩
    have hy0 : τ < y := lt_of_le_of_ne hy.1 fun h => hs'.1.ne (by rw [← h, hσ0])
    exact ⟨(hσ y ⟨hy0, hy.2⟩).1, (hσ y ⟨hy0, hy.2⟩).2.1⟩
  have hpos : ∀ y ∈ Icc r v, x.1.η y = phys (e.trace τ) o (G (value (w.1.run (σ y)))) := fun y hy =>
    (hσ y ⟨hr.trans_le hy.1, hy.2⟩).2.2
  refine ⟨σ r, σ v, ht0, htt, hσ1.le, fun s hs' => ⟨_, (hcv s hs').2, (hcv s hs').1.symm⟩,
    hpos r ⟨le_rfl, hrv.le⟩, fun s hs' => ?_, ?_⟩
  · obtain ⟨y, hy, rfl⟩ := onto s hs'
    exact ⟨y, hy, hpos y hy⟩
  -- the arcs
  have hz : 0 < o.z.im := X.C.hz
  have hK : Hull (e.trace τ) := X.C.hull
  have hGH : MapsTo G H (Hp o) := fun u hu => ⟨X.C.chart.maps hu, fun h2 => X.C.ne u hu (by
    rw [mem_singleton_iff] at h2; rw [h2]; exact N24_1Fin.f_center)⟩
  have hΦ : ContinuousOn (fun u => phys (e.trace τ) o (G u) + z) H :=
    ((phys_cont hK hz).comp X.C.chart.diff.continuousOn hGH).add continuousOn_const
  have h0s : ∀ s ∈ Icc (σ r) (σ v), s ∈ Ioc 0 (σ v) := fun s hs' => ⟨ht0.trans_le hs'.1, hs'.2⟩
  have hval : ContinuousOn (fun s => value (w.1.run s)) (Icc (σ r) (σ v)) := by
    rw [(OnePoint.isOpenEmbedding_coe (X := ℂ)).isInducing.continuousOn_iff]
    exact ((N17_2Window.continuous_run w.1).continuousOn (s := Icc (σ r) (σ v))).congr
      fun s hs' => (hcv s (h0s s hs')).1.symm
  have hmH : MapsTo (fun s => value (w.1.run s)) (Icc (σ r) (σ v)) H := fun s hs' => (hcv s (h0s s hs')).2.1
  have hKc : IsCompact (pt '' ((fun s => value (w.1.run s)) '' Icc (σ r) (σ v))) :=
    (isCompact_Icc.image_of_continuousOn hval).image OnePoint.continuous_coe
  have e1 : (w.1.part (σ r) (σ v)).map (atInfinity fun u => phys (e.trace τ) o (G u) + z) =
      arc (fun s => phys (e.trace τ) o (G (value (w.1.run s))) + z) (σ r) (σ v) := by
    rw [part_eq_partOf, map_part_raw htt.le hKc (fun s hs' => ?_)
      ((contOn_atInfinity QuantumZipper.isOpen_H hΦ).mono (image_mono hmH.image_subset))]
    · refine N17_2Chart.ofFun_congr fun u => ?_
      rw [← run_ex, (hcv _ (h0s _ ⟨by nlinarith [u.2.1], by nlinarith [u.2.2]⟩)).1]
      rfl
    · rw [← run_ex, (hcv s (h0s s hs')).1]
      exact ⟨_, ⟨s, hs', rfl⟩, rfl⟩
  have hη : ContinuousOn x.1.η (Icc r v) := hA.2.1.1.2.2.1.mono fun y hy => hy.2.trans hv
  rw [e1]
  refine (N28_2Fin.arc_of_fol (σ := σ) hrv (hη.add continuousOn_const) (hΦ.comp hval hmH)
    ⟨hσc.mono hsub, hσm.mono hsub, fun y hy => ?_⟩).symm
  show phys (e.trace τ) o (G (value (w.1.run (σ y)))) + z = x.1.η y + z
  rw [hpos y hy]

end IGBlueprint.Lib.N27_5Cap
