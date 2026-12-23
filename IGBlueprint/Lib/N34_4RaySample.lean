import IGBlueprint.Lib.N40_3FinPerPoo
import IGBlueprint.Lib.N32_3FinCl
import IGBlueprint.Lib.N31_7FinFork
import IGBlueprint.Lib.N28_2P5Nest
import IGBlueprint.Lib.N28_2P3Cong
import IGBlueprint.Lib.N29_12FinLoc
import IGBlueprint.Lib.N28_2FinAC
import IGBlueprint.Lib.N27_3_FieldTransfer

/-!
# Node 34.4: what holds almost surely in one plane field (piece B1 of `bandReading`)

`ae_raySampleGood`: the world of the two families of rays, both sides of every ray, the reading of the rays by the local
graph maps, and the landing property of every pair of rays from the seeds. The landing property is new for the plane: it
holds for ordinary rays in discs (`ordLand`), a disc field is equivalent to the plane field on a smaller disc, and a ray of
a disc field is the plane ray as long as this ray stays in the smaller disc.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped NNReal ENNReal Real

namespace IGBlueprint.Lib.N34_4

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N28_2Fin IGBlueprint.Lib.N28_4Fin IGBlueprint.Lib.N29_11Fin
open IGBlueprint.Lib.N29_12Fin IGBlueprint.Lib.N28_2FinPer
open IGBlueprint.Lib.N27_5Fin (exists_family ordinary_precomp regions regions_open)
open IGBlueprint.Lib.N31_7Fin (Fork)
open IGBlueprint.Lib.N32_1Fin (World pth)
open IGBlueprint.Lib.N28_2P5 (Kn Kn_countable Kn_valid)

variable {k : ℝ}

/-! ### A ray of a disc field and the plane ray -/

/-- **A ray of a disc field is the plane ray** as long as the plane ray stays in a window where the two fields agree. -/
theorem agree_proper (hk : flowing k) {hG : PlaneGraph (sd k)} {F : WPField (sd k).r → PlaneRay} {θ : ℝ} {z : ℂ}
    {V W : Window} (hV : V ≤ W) {f : Fld W} {γ : Ray} {g : PlaneField} (h : Pd hk hG θ z f γ)
    (h' : Rd hk hG F θ z g) (hfg : restrictField V f = restrictField V g) (hz : z ∈ points V) {t : ℝ}
    (ht : ∀ q ≤ t, ln F θ z g q ∈ points V) :
    ∀ q ≤ t, q ∈ N25_6Fin.Alive (around W z) γ ∧ N25_6Fin.posAt (around W z) γ q + z = ln F θ z g q := by
  obtain ⟨a, b, hP, hb, hT⟩ := windows h'.nice (N := {w | w + z ∈ points V})
    (V.isOpen.preimage (continuous_id.add continuous_const)) (by simpa using hz) ht
  have hbV : ∀ w ∈ points (cw b), w + z ∈ points V := fun w hw => hb (subset_closure hw)
  have hbW : insideCompactly (cw b) (around W z) := ⟨compact_cw b, fun w hw => N25_1Fin.mem_around.2 (hV (hb hw))⟩
  have h0a : (0 : ℂ) ∈ points (cw a) := hP.1
  have haW : insideCompactly (cw a) (around W z) :=
    ⟨compact_cw a, hP.2.2.2.1.2.trans (subset_closure.trans hbW.2)⟩
  have h1 := h.read a b hP hbW
  rw [← move_restrict hV (subset_closure.trans hbW.2) around_maps hbV, hfg, ← part_eq hk hbV, h'.read a b hP] at h1
  have hadm := h.rg.adm_stop h0a haW
  have hgeo1 := hadm.geometricTo_le le_rfl
  have hgeo0 := (stp_of_nice h'.nice (cw a)).geo
  obtain ⟨N', hN⟩ := N25_1Fin.exists_level h.rg.ex haW
  have hstop : Ray.stop (around W z) (cw a) γ = (γ N').exitRay (cw a) :=
    h.rg.stop_eq h0a haW (subset_closure.trans hN)
  have hNl := (h.rg.adm N').leaves
  have hNout : (γ N').η ((γ N').exitTime (exhauster (around W z) N')) ∉ points (cw a) :=
    fun h1 => hNl.1 (hN (subset_closure h1))
  have hNW : N22_1Fin.Leaves (cw a) (γ N') :=
    N22_1Fin.leaves_of h0a (h.rg.adm N').tendsto (h.rg.adm N').continuous_η ⟨_, hNout⟩
  have hTe : (γ N').exitTime (cw a) ≤ Ray.endTime (around W z) γ N' :=
    N22_1Fin.exitTime_le h0a (h.rg.adm N').tendsto hNout
  have hT1 : (Ray.stop (around W z) (cw a) γ).exitTime (cw a) = (γ N').exitTime (cw a) := by
    rw [hstop]; exact N22_1Fin.exitTime_congr (N22_1Fin.SamePast.absolute (γ N') _) hNW le_rfl
  intro q hq
  have hm := N26_1Fin.match_time hgeo0 hgeo1 h1 (show q ≤ _ from hq.trans hT.le)
  have hq1 : q ≤ (γ N').exitTime (cw a) := hT1 ▸ hm.1
  have hη : (Ray.stop (around W z) (cw a) γ).η q = N25_6Fin.posAt (around W z) γ q := by
    rw [(h.fine.walks.read (hq1.trans hTe)).2, hstop]
    show (γ N').η (min ((γ N').exitTime (cw a)) q) = _
    rw [min_eq_right hq1]
  refine ⟨⟨N', hq1.trans hTe⟩, ?_⟩
  show _ = (ray F θ z g).η q + z
  rw [← hη, hm.2]

/-! ### The landing property in another field -/

private theorem ahead_congr {D W : Set ℂ} {u : ℂ} {N : Nest} {e : Side} {p p' q q' : ℝ → ℂ} {τ σ : ℝ} {χ : ℂ → ℂ}
    (h : Ahead D W u N e p τ χ q σ) (hp : ∀ᶠ t in 𝓝 τ, p t = p' t) (hq : ∀ᶠ t in 𝓝 σ, q t = q' t) :
    Ahead D W u N e p' τ χ q' σ := by
  refine ⟨h.holo, h.bij, h.base, h.cont, h.inj, h.maps, h.wall, ?_, ?_⟩
  · obtain ⟨x, hx, hx'⟩ := h.back
    exact ⟨x, hx, (hx'.and (hp.filter_mono nhdsWithin_le_nhds)).mono fun t ht => ⟨ht.1.1, ht.1.2.trans ht.2⟩⟩
  · obtain ⟨x, hx, hx'⟩ := h.ahead
    exact ⟨x, hx, (hx'.and (hq.filter_mono nhdsWithin_le_nhds)).mono fun t ht => ⟨ht.1.1, ht.1.2.trans ht.2⟩⟩

/-- The field in a chart of a cell of `D` only depends on the field on a window around `D`. -/
theorem coord_same {N : Nest} (hN : N.valid) {χ : ℂ → ℂ} {α : ℂ → ℝ} {D E : Set ℂ} {u : ℂ} {V W : Window}
    (hV : V ≤ W) {f : Fld W} {g : PlaneField} (hfg : restrictField V f = restrictField V g) (hDV : D ⊆ points V)
    (hd : DifferentiableOn ℂ χ H) (hb : BijOn χ H (N28_2FinPer.cellOf D E u)) (hα : Lift H χ α) (σ : ℝ) :
    coordField N.middle.inside χ α σ f = coordField N.middle.inside χ α σ g := by
  have hM : points N.middle.inside ⊆ H := N4_1.inside_le_hWin hN.2.1
  have hm : MapsTo χ (points N.middle.inside) (points V) := fun w hw =>
    hDV (connectedComponentIn_subset _ _ (hb.mapsTo (hM hw))).1
  rw [← N27_3.coordField_restrict hm hV (hd.mono hM) (hb.injOn.mono hM) (hα.1.mono hM) σ f,
    ← N27_3.coordField_restrict (U := ⊤) hm le_top (hd.mono hM) (hb.injOn.mono hM) (hα.1.mono hM) σ g, hfg]

/-- **The landing property passes to another field and another pair of passages**, if around every bounded region and
up to every time there is a window in which they agree. -/
theorem pairLand_transfer {𝒩 : Set Nest} (h𝒩 : ∀ N ∈ 𝒩, N.valid) {g : PlaneField} {a' c' : Passage}
    (ha' : a'.I = univ) (hc' : c'.I = univ)
    (H0 : ∀ D₀ : Set ℂ, Bornology.IsBounded D₀ → ∀ T : ℝ, ∃ (V W : Window) (f : Fld W) (a c : Passage),
      closure D₀ ⊆ points V ∧ V ≤ W ∧ restrictField V f = restrictField V g ∧
      (∀ q ≤ T, q ∈ a.I ∧ a.pos q = a'.pos q) ∧ (∀ q ≤ T, q ∈ c.I ∧ c.pos q = c'.pos q) ∧ PairLand 𝒩 k f a c) :
    PairLand 𝒩 k (U := ⊤) g a' c' := by
  intro D₀ hD hb _ s₀ s₁ t₀ t₁ hF
  obtain ⟨V, W, f, a, c, hDV, hV, hfg, ha, hc, hp⟩ := H0 D₀ hb (max (s₁ : ℝ) t₁ + 1)
  set T := max (s₁ : ℝ) t₁ + 1 with hTd
  have hs1 : (s₁ : ℝ) < T := (le_max_left _ _).trans_lt (lt_add_one _)
  have ht1 : (t₁ : ℝ) < T := (le_max_right _ _).trans_lt (lt_add_one _)
  have ea : ∀ J : Set ℝ, J ⊆ Iic T → a.pos '' J = a'.pos '' J := fun J hJ =>
    image_congr fun q hq => (ha q (hJ hq)).2
  have ec : ∀ J : Set ℝ, J ⊆ Iic T → c.pos '' J = c'.pos '' J := fun J hJ =>
    image_congr fun q hq => (hc q (hJ hq)).2
  have iIcc : ∀ x y : ℝ, y ≤ T → Icc x y ⊆ Iic T := fun _ _ h _ hq => hq.2.trans h
  have iIoc : ∀ x y : ℝ, y ≤ T → Ioc x y ⊆ Iic T := fun _ _ h _ hq => hq.2.trans h
  have ia : ∀ x y : ℝ, y ≤ T → a.pos '' Icc x y = a'.pos '' Icc x y := fun x y h => ea _ (iIcc x y h)
  have ic : ∀ x y : ℝ, y ≤ T → c.pos '' Icc x y = c'.pos '' Icc x y := fun x y h => ec _ (iIcc x y h)
  have ja : ∀ x y : ℝ, y ≤ T → a.pos '' Ioc x y = a'.pos '' Ioc x y := fun x y h => ea _ (iIoc x y h)
  have jc : ∀ x y : ℝ, y ≤ T → c.pos '' Ioc x y = c'.pos '' Ioc x y := fun x y h => ec _ (iIoc x y h)
  have pa : ∀ s ≤ T, a.earlier s = a'.earlier s := fun s hs => by
    have h1 : a.I ∩ Iic s = Iic s := inter_eq_right.2 fun q hq => (ha q (le_trans hq hs)).1
    unfold Passage.earlier
    rw [h1, ha', univ_inter, ea _ (Iic_subset_Iic.2 hs)]
  have pc : ∀ s ≤ T, c.earlier s = c'.earlier s := fun s hs => by
    have h1 : c.I ∩ Iic s = Iic s := inter_eq_right.2 fun q hq => (hc q (le_trans hq hs)).1
    unfold Passage.earlier
    rw [h1, hc', univ_inter, ec _ (Iic_subset_Iic.2 hs)]
  have hlt : (s₀ : ℝ) < s₁ := by exact_mod_cast hF.lt
  have hlt' : (t₀ : ℝ) < t₁ := by exact_mod_cast hF.lt'
  have hs0 : (s₀ : ℝ) ≤ T := (hlt.trans hs1).le
  have ht0 : (t₀ : ℝ) ≤ T := (hlt'.trans ht1).le
  have hFa : N27_3Fin.Frm D₀ a c s₀ s₁ t₀ t₁ := by
    refine ⟨hF.lt, hF.lt', (ha _ hs1.le).1, (hc _ ht1.le).1, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · exact hF.inj.congr fun q hq => (ha q (hq.2.trans hs1.le)).2.symm
    · exact hF.inj'.congr fun q hq => (hc q (hq.2.trans ht1.le)).2.symm
    · rw [ia _ _ hs1.le]; exact hF.sub
    · rw [ic _ _ ht1.le]; exact hF.sub'
    · rw [ja _ _ hs1.le, pa _ hs0]; exact hF.off
    · rw [jc _ _ ht1.le, pc _ ht0]; exact hF.off'
    · rw [ia _ _ hs1.le, pc _ ht0]; exact hF.cross
    · rw [ic _ _ ht1.le, pa _ hs0]; exact hF.cross'
    · rw [pa _ hs0]; exact hF.reach
    · rw [pc _ ht0]; exact hF.reach'
    · obtain ⟨s, hs, t, ht, he⟩ := hF.meet
      exact ⟨s, hs, t, ht, by rw [(ha s (hs.2.trans hs1).le).2, (hc t (ht.2.trans ht1).le).2]; exact he⟩
  intro T' hT' hnot s' hs' t' ht' hm hfirst
  have hT'T : T' ≤ T := (hT'.2.trans ht1).le
  have hs'T : s' < T := hs'.2.trans hs1
  have ht'T : t' < T := (ht'.2.trans hT'.2.le).trans_lt ht1
  obtain ⟨B, hBo, hBs, cl1, cl2⟩ := hp D₀ hD hb (hDV.trans hV) s₀ s₁ t₀ t₁ hFa T' hT'
    (by rw [(ha _ hs1.le).2, ic _ _ hT'T]; exact hnot) s' hs' t' ht'
    (by rw [(ha _ hs'T.le).2, (hc _ ht'T.le).2]; exact hm)
    (fun v hv => by rw [(hc v (hv.2.trans ht'T).le).2, ia _ _ hs1.le]; exact hfirst v hv)
  have near : ∀ x : ℝ, x < T → (∀ᶠ t in 𝓝 x, a'.pos t = a.pos t) ∧ (∀ᶠ t in 𝓝 x, c'.pos t = c.pos t) ∧
      (∀ᶠ t in 𝓝 x, a.pos t = a'.pos t) ∧ (∀ᶠ t in 𝓝 x, c.pos t = c'.pos t) := fun x hx => by
    have h1 := Iio_mem_nhds hx
    exact ⟨mem_of_superset h1 fun t ht => (ha t (le_of_lt ht)).2.symm,
      mem_of_superset h1 fun t ht => (hc t (le_of_lt ht)).2.symm,
      mem_of_superset h1 fun t ht => (ha t (le_of_lt ht)).2,
      mem_of_superset h1 fun t ht => (hc t (le_of_lt ht)).2⟩
  have hDsub : ∀ D : Set ℂ, D ⊆ B ∩ D₀ → D ⊆ points V := fun D h x hx => hDV (subset_closure (h hx).2)
  refine ⟨B ∩ D₀, hBo.inter (regions_open hD), fun x hx => ⟨hBs (by rwa [ia _ _ hs1.le, ic _ _ hT'T]), hF.sub hx.1⟩,
    ?_, ?_⟩
  · intro D hDr hDB N hN i e χ α hA hL hBk
    have hco := coord_same (h𝒩 N hN) hV hfg (hDsub D hDB) hA.holo hA.bij hL (chi k)
    have hA' : Ahead D (a.pos '' Ioc (s₀ : ℝ) s₁ ∪ c.pos '' Ioc (t₀ : ℝ) t') (N28_2Fin.ratC i) N e c.pos t' χ
        a.pos s' := by
      rw [ja _ _ hs1.le, jc _ _ ht'T.le]
      exact ahead_congr hA (near t' ht'T).2.1 (near s' hs'T).1
    have hBk' : Banked k N e χ α f := by
      obtain ⟨v, c₀, hv, h1⟩ := hBk
      exact ⟨v, c₀, hv, fun j => by rw [hco]; exact h1 j⟩
    obtain ⟨τ', hτ', hr⟩ := cl1 D hDr (hDB.trans inter_subset_left) N hN i e χ α hA' hL hBk'
    exact ⟨τ', hτ', N28_2P3.landRead_congr (c₀ := 0) hr (by rw [hco, N25_2Pin.shift_zero])
      fun t ht => (hc t (ht.2.trans (hτ'.2.trans ht1).le)).2⟩
  · rintro ⟨D', hD'r, hD'B, N', hN', i', e', χ', hl⟩ D hDr hDB N hN i e τ hτ hcp ⟨r, hr, hfr⟩ χ α hl2 hL
    have hτT : τ < T := (hτ.2.trans hT'.2.le).trans_lt ht1
    have hl' : Lands D' (a.pos '' Ioc (s₀ : ℝ) s₁ ∪ c.pos '' Ioc (t₀ : ℝ) t') (N28_2Fin.ratC i') N' e' c.pos t'
        χ' := by
      rw [ja _ _ hs1.le, jc _ _ ht'T.le]
      exact N28_2P3.lands_congr (h𝒩 N' hN') hl (near t' ht'T).2.1 rfl inter_subset_right fun _ _ h => h
    have hl2' : Lands D (a.pos '' Ioc (s₀ : ℝ) s₁ ∪ c.pos '' Ioc (t₀ : ℝ) τ) (N28_2Fin.ratC i) N e c.pos τ χ := by
      rw [ja _ _ hs1.le, jc _ _ hτT.le]
      exact N28_2P3.lands_congr (h𝒩 N hN) hl2 (near τ hτT).2.1 rfl inter_subset_right fun _ _ h => h
    have hco := coord_same (h𝒩 N hN) hV hfg (hDsub D hDB) hl2.holo hl2.bij hL (chi k)
    obtain ⟨τ', hτ', hrd⟩ := cl2 ⟨D', hD'r, hD'B.trans inter_subset_left, N', hN', i', e', χ', hl'⟩ D hDr
      (hDB.trans inter_subset_left) N hN i e τ hτ (by rw [(hc τ hτT.le).2, ia _ _ hs1.le]; exact hcp)
      ⟨r, hr, fun v hv => by rw [(hc v (hv.2.trans hτT).le).2, ia _ _ hs1.le]; exact hfr v hv⟩ χ α hl2' hL
    exact ⟨τ', hτ', N28_2P3.landRead_congr (c₀ := 0) hrd (by rw [hco, N25_2Pin.shift_zero])
      fun t ht => (hc t (ht.2.trans (hτ'.2.trans ht1).le)).2⟩

/-! ### A list of rays in a disc, and in the plane -/

/-- Ordinary rays of a disc field from a list of points, with all landings. -/
theorem ae_pool_list (hk : flowing k) (hG : PlaneGraph (sd k)) {𝒩 : Set Nest} (h𝒩 : 𝒩.Countable)
    (hN : ∀ N ∈ 𝒩, N.valid) {V : Window} (hV : Greenian V) (hVt : V ≠ ⊤) (hVc : IsConnected (points V))
    (hcpt : IsCompact (closure (points V))) (z : ℕ → ℂ) (hz : ∀ n, z n ∈ points V) (φ : ℕ → ℝ) :
    ∀ᵐ f ∂gffLaw V 0, ∃ γ : ℕ → Ray, (∀ n, Pd hk hG (φ n) (z n) f (γ n)) ∧ ∀ n m, n ≠ m →
      PairLand 𝒩 k f (Passage.ray V (z n) (γ n) k (φ n)) (Passage.ray V (z m) (γ m) k (φ m)) := by
  classical
  obtain ⟨Λ, hΛ, hΛi⟩ := exists_family hk hV hVt hVc z hz φ
  have hprob : IsProbabilityMeasure Λ := hΛ.2.2.1
  have hlaw : Λ.map Prod.fst = (Background.proper V 0).law := hΛ.2.2.2.1.2
  have hlaw' : Λ.map Prod.fst = gffLaw V 0 := hlaw.trans (ite_eq_right hVt)
  have a1 : ∀ᵐ y ∂Λ, ∀ n, Pd hk hG (φ n) (z n) (y.1 : Fld V) (raysOf y n) := by
    refine ae_all_iff.2 fun n => ?_
    have h1 := typical_hb hk hG V (z n) (φ n) (hz n) hV hVc
    have h0 := hΛi n
    rw [show (fun u : ℂ => (0 : ℂ → ℝ) (u + z n) + φ n * (Seed.flow k 0 0).σ) = fun _ => φ n * chi k from
      funext fun u => zero_add _] at h0
    rw [← h0] at h1
    have h2 : ∀ᵐ y ∂Λ, (raysOf y n, moveField (around V (z n)) (z n) (φ n * chi k) y.1) ∈ hb hk hG V (z n) (φ n) := by
      refine ae_of_ae_map (f := fun y : Std V => (raysOf y n, moveField (around V (z n)) (z n) (φ n * chi k) y.1)) ?_ h1
      exact (((measurable_pi_iff.1 measurable_raysOf n)).prodMk
        ((measurable_moveField around_maps).comp measurable_fst)).aemeasurable
    filter_upwards [h2] with e he
    obtain ⟨b1, b2, b3⟩ := he hcpt
    exact ⟨b1, b2, b3⟩
  have a2 : ∀ᵐ y ∂Λ, ∀ n m, n ≠ m → PairLand 𝒩 k (y.1 : Fld V) (Passage.ray V (z n) (raysOf y n) k (φ n))
      (Passage.ray V (z m) (raysOf y m) k (φ m)) := by
    refine ae_all_iff.2 fun n => ae_all_iff.2 fun m => ?_
    by_cases hnm : n = m
    · exact ae_of_all _ fun _ h => absurd hnm h
    have h1 := ordinary_precomp hΛ (![n, m]) (by
      intro a b h
      fin_cases a <;> fin_cases b <;> simp_all)
    have hdom : N27_3K1.Dom V (0 : ℂ → ℝ) := ⟨hV, hVc, hVt, fun x _ =>
      (InnerProductSpace.harmonicOnNhd_const (0 : ℝ) (s := univ)) x trivial⟩
    have h2 := ordLand hk (N28_2P9.gate_ahead hk) 𝒩 h𝒩 hN V 0 Λ _ _ _ _ hdom h1
    exact h2.mono fun y hy _ => hy
  have hstd : StandardBorelSpace (Fld V) := LQGMetric.standardBorelSpace_distOn V
  rw [← hlaw']
  have h3 : ∀ᵐ y ∂Λ, ∃ γ : ℕ → Ray, (∀ n, Pd hk hG (φ n) (z n) (Prod.fst y : Fld V) (γ n)) ∧ ∀ n m, n ≠ m →
      PairLand 𝒩 k (Prod.fst y : Fld V) (Passage.ray V (z n) (γ n) k (φ n)) (Passage.ray V (z m) (γ m) k (φ m)) := by
    filter_upwards [a1, a2] with y b1 b2
    exact ⟨raysOf y, b1, b2⟩
  exact AeFactor.ae_map_of_ae measurable_fst h3

/-- The same with a plane field, which agrees with the disc field on a smaller disc. -/
theorem ae_pool_plane (hk : flowing k) (hG : PlaneGraph (sd k)) {𝒩 : Set Nest} (h𝒩 : 𝒩.Countable)
    (hN : ∀ N ∈ 𝒩, N.valid) {V W : Window} (hW : Greenian W) (hWt : W ≠ ⊤) (hWc : IsConnected (points W))
    (hcpt : IsCompact (closure (points W))) (hVne : (points V).Nonempty) (hVc : IsCompact (closure (points V)))
    (hVW : closure (points V) ⊆ points W) (z : ℕ → ℂ) (hz : ∀ n, z n ∈ points W) (φ : ℕ → ℝ) :
    ∀ᵐ g ∂plaw (sd k), ∃ (f : Fld W) (γ : ℕ → Ray), restrictField V f = restrictField V g ∧
      (∀ n, Pd hk hG (φ n) (z n) f (γ n)) ∧ ∀ n m, n ≠ m →
        PairLand 𝒩 k f (Passage.ray W (z n) (γ n) k (φ n)) (Passage.ray W (z m) (γ m) k (φ m)) := by
  have hp : (sd k).good := good hk
  have hVW' : V ≤ W := fun w hw => hVW (subset_closure hw)
  have hs1 : StandardBorelSpace (Fld W) := LQGMetric.standardBorelSpace_distOn W
  have hs2 : StandardBorelSpace (Fld V) := LQGMetric.standardBorelSpace_distOn V
  have hprob : IsProbabilityMeasure (gffLaw W 0) := N25_2.isProbabilityMeasure_gffLaw hW.2
    (continuousOn_const.locallyIntegrableOn W.isOpen.measurableSet)
  let Q : Fld V → Prop := fun H => ∃ (f : Fld W) (γ : ℕ → Ray), restrictField V f = H ∧
    (∀ n, Pd hk hG (φ n) (z n) f (γ n)) ∧ ∀ n m, n ≠ m →
      PairLand 𝒩 k f (Passage.ray W (z n) (γ n) k (φ n)) (Passage.ray W (z m) (γ m) k (φ m))
  have a2 : ∀ᵐ f ∂gffLaw W 0, Q (restrictField V f) :=
    (ae_pool_list hk hG h𝒩 hN hW hWt hWc hcpt z hz φ).mono fun f ⟨γ, h1⟩ => ⟨f, γ, rfl, h1⟩
  have a3 := AeFactor.ae_map_of_ae (N25_2.measurable_restrictField hVW') a2
  have hac : (plaw (sd k)).map (restrictField V) ≪ (gffLaw W 0).map (restrictField V) := by
    unfold plaw
    rw [N28_3.plane_background_law hp]
    exact plane_ac (N21_2.seed_r_pos hp) hW hVne hVc hVW
  exact ae_of_ae_map (N25_2.measurable_restrictField le_top).aemeasurable (hac.ae_le a3)

/-- **The landing property of plane rays**, for a list of starting points and angles. -/
theorem ae_pairLand (hk : flowing k) (hG : PlaneGraph (sd k)) {F : WPField (sd k).r → PlaneRay}
    (hF : PlaneVersion (sd k) F) {𝒩 : Set Nest} (h𝒩 : 𝒩.Countable) (hN : ∀ N ∈ 𝒩, N.valid) (z : ℕ → ℂ) (φ : ℕ → ℝ) :
    ∀ᵐ g ∂plaw (sd k), ∀ i j, i ≠ j →
      PairLand 𝒩 k (U := ⊤) g (pass (ln F (φ i) (z i) g)) (pass (ln F (φ j) (z j) g)) := by
  classical
  let y : ℕ → ℕ → ℂ := fun n m => if ‖z m‖ < n + 1 then z m else 0
  have h1 : ∀ᵐ g ∂plaw (sd k), ∀ n : ℕ, ∃ (f : Fld (ballWin 0 (n + 2))) (γ : ℕ → Ray),
      restrictField (ballWin 0 (n + 1)) f = restrictField (ballWin 0 (n + 1)) g ∧
      (∀ m, Pd hk hG (φ m) (y n m) f (γ m)) ∧ ∀ m l, m ≠ l →
        PairLand 𝒩 k f (Passage.ray (ballWin 0 (n + 2)) (y n m) (γ m) k (φ m))
          (Passage.ray (ballWin 0 (n + 2)) (y n l) (γ l) k (φ l)) := by
    refine ae_all_iff.2 fun n => ?_
    have h1 : (0 : ℝ) < n + 1 := by positivity
    have h2 : (0 : ℝ) < n + 2 := by positivity
    obtain ⟨g1, g2, g3⟩ := disc_facts (q := 0) h2
    have hb : ∀ r : ℝ, IsCompact (closure (ball (0 : ℂ) r)) := fun r => isBounded_ball.isCompact_closure
    refine ae_pool_plane hk hG h𝒩 hN g1 g2 g3 (by rw [points_ball]; exact hb _)
      (by rw [points_ball]; exact nonempty_ball.2 h1) (by rw [points_ball]; exact hb _) ?_ (y n) (fun m => ?_) φ
    · rw [points_ball, points_ball]
      exact closure_ball_subset_closedBall.trans (closedBall_subset_ball (by linarith))
    · rw [points_ball, mem_ball_zero_iff]
      show ‖ite _ _ _‖ < _
      split_ifs with h
      · linarith
      · rw [norm_zero]; exact h2
  have h2 : ∀ᵐ g ∂plaw (sd k), ∀ i, Rd hk hG F (φ i) (z i) g := ae_all_iff.2 fun i => ae_rd hk hG hF (φ i) (z i)
  filter_upwards [h1, h2] with g A B i j hij
  refine pairLand_transfer hN rfl rfl fun D₀ hb T => ?_
  have hbd : ∀ m, ∃ R : ℝ, 0 ≤ R ∧ ∀ q ≤ T, ‖ln F (φ m) (z m) g q‖ ≤ R := fun m => by
    obtain ⟨R, hR⟩ := (N26_3Fin.compact_trace (B m).nice.full.st T).isBounded.exists_norm_le
    refine ⟨max R 0 + ‖z m‖, add_nonneg (le_max_right _ _) (norm_nonneg _), fun q hq => ?_⟩
    exact (norm_add_le _ _).trans
      (add_le_add_left ((hR _ (mem_insert_of_mem _ ⟨q, hq, rfl⟩)).trans (le_max_left _ _)) _)
  obtain ⟨Ri, hi0, hi⟩ := hbd i
  obtain ⟨Rj, hj0, hj⟩ := hbd j
  obtain ⟨RD, hD⟩ := hb.exists_norm_le
  obtain ⟨n, hn⟩ := exists_nat_gt (Ri + Rj + max RD 0 + ‖z i‖ + ‖z j‖)
  have m0 := le_max_right RD 0
  have m1 := le_max_left RD 0
  have zi := norm_nonneg (z i)
  have zj := norm_nonneg (z j)
  have hzi : ‖z i‖ < n + 1 := by linarith
  have hzj : ‖z j‖ < n + 1 := by linarith
  have ei : y n i = z i := ite_eq_left hzi
  have ej : y n j = z j := ite_eq_left hzj
  obtain ⟨f, γ, hfg, hpd, hpl⟩ := A n
  have hV : ballWin 0 (n + 1) ≤ ballWin 0 (n + 2) := fun w hw => by
    change w ∈ points (ballWin 0 (n + 2))
    change w ∈ points (ballWin 0 (n + 1)) at hw
    rw [points_ball] at hw ⊢
    exact ball_subset_ball (by linarith) hw
  have key : ∀ m, y n m = z m → ‖z m‖ < n + 1 → (∀ q ≤ T, ‖ln F (φ m) (z m) g q‖ < n + 1) → ∀ q ≤ T,
      q ∈ (Passage.ray (ballWin 0 (n + 2)) (y n m) (γ m) k (φ m)).I ∧
        (Passage.ray (ballWin 0 (n + 2)) (y n m) (γ m) k (φ m)).pos q = ln F (φ m) (z m) g q := by
    intro m em hzm hpos q hq
    have h3 := hpd m
    rw [em] at h3 ⊢
    obtain ⟨c1, c2⟩ := agree_proper hk hV h3 (B m) hfg (by rw [points_ball, mem_ball_zero_iff]; exact hzm)
      (fun s hs => by rw [points_ball, mem_ball_zero_iff]; exact hpos s hs) q hq
    exact ⟨c1, (h3.fine.pos_eq c1).trans c2⟩
  refine ⟨ballWin 0 (n + 1), ballWin 0 (n + 2), f, _, _, ?_, hV, hfg,
    key i ei hzi (fun q hq => (hi q hq).trans_lt (by linarith)),
    key j ej hzj (fun q hq => (hj q hq).trans_lt (by linarith)), hpl i j hij⟩
  rw [points_ball]
  refine (closure_minimal (fun w hw => ?_) isClosed_closedBall).trans
    (closedBall_subset_ball (show max RD 0 < (n : ℝ) + 1 by linarith))
  rw [mem_closedBall_zero_iff]
  exact (hD w hw).trans m1

/-! ### Piece B1 -/

/-- The landing property with the lower ray as the second one. -/
theorem ae_land_neg {k : ℝ} (hk : flowing k) (hG : PlaneGraph (sd k)) {F : WPField (sd k).r → PlaneRay}
    (hF : PlaneVersion (sd k) F) (z : ℂ) :
    ∀ᵐ h ∂plaw (sd k), ∀ θ ∈ ({π / 2, -π / 2} : Set ℝ), ∀ a ∈ N32_3Fin.seeds z, ∀ u ∈ N32_3Fin.seeds z,
      (a, θ) ≠ (u, -π / 2) → PairLand Kn k (U := ⊤) h (pass (pth (N32_1Fin.rays F θ h) a))
        (pass (pth (N32_1Fin.rays F (-π / 2) h) u)) := by
  have hc : (N32_3Fin.seeds z ×ˢ ({π / 2, -π / 2} : Set ℝ)).Countable :=
    (N32_3Fin.seeds_countable z).prod ((countable_singleton _).insert _)
  obtain ⟨e, he⟩ := hc.exists_eq_range ⟨(z, π / 2), mem_insert _ _, mem_insert _ _⟩
  filter_upwards [ae_pairLand hk hG hF Kn_countable Kn_valid (fun n => (e n).1) (fun n => (e n).2)]
    with h h5 θ hθ a ha u hu hne
  have m1 : (a, θ) ∈ range e := he ▸ ⟨ha, hθ⟩
  have m2 : (u, -π / 2) ∈ range e := he ▸ ⟨hu, mem_insert_of_mem _ rfl⟩
  obtain ⟨i, hi⟩ := m1
  obtain ⟨j, hj⟩ := m2
  have hij : i ≠ j := fun hc => hne (hi.symm.trans (hc ▸ hj))
  have := h5 i j hij
  simp only [hi, hj] at this
  exact this


/-- **What holds almost surely in one plane field.** -/
structure RaySampleGood {k : ℝ} (hk : flowing k) (hG : PlaneGraph (sd k)) (F : WPField (sd k).r → PlaneRay)
    (S : Set ℂ) (h : PlaneField) : Prop where
  world : World k (N32_1Fin.rays F (π / 2) h) (N32_1Fin.rays F (-π / 2) h) S
  fork : ∀ θ ∈ ({π / 2, -π / 2} : Set ℝ), ∀ u ∈ S, Fork (pth (N32_1Fin.rays F θ h) u) (pth (N32_1Fin.rays F θ h))
  read : ∀ u ∈ S, ∀ a b, Pr (cw a) (cw b) →
    lg hk hG (cw a) (cw b) ((N28_4Fin.nf (sd k).r u (π / 2 * (sd k).σ) h).part (cw b)) =
      (N32_1Fin.rays F (π / 2) h u).exitPath (cw a)
  /-- The same for the lower ray: B3 compares a lower helper wall in the two samples. -/
  read_neg : ∀ u ∈ S, ∀ a b, Pr (cw a) (cw b) →
    lg hk hG (cw a) (cw b) ((N28_4Fin.nf (sd k).r u (-π / 2 * (sd k).σ) h).part (cw b)) =
      (N32_1Fin.rays F (-π / 2) h u).exitPath (cw a)
  land : ∀ θ ∈ ({π / 2, -π / 2} : Set ℝ), ∀ a ∈ S, ∀ u ∈ S, (a, θ) ≠ (u, π / 2) →
    PairLand Kn k (U := ⊤) h (pass (pth (N32_1Fin.rays F θ h) a)) (pass (pth (N32_1Fin.rays F (π / 2) h) u))
  /-- The same with the lower ray as the second one. -/
  land_neg : ∀ θ ∈ ({π / 2, -π / 2} : Set ℝ), ∀ a ∈ S, ∀ u ∈ S, (a, θ) ≠ (u, -π / 2) →
    PairLand Kn k (U := ⊤) h (pass (pth (N32_1Fin.rays F θ h) a)) (pass (pth (N32_1Fin.rays F (-π / 2) h) u))

theorem ae_raySampleGood {k : ℝ} (hk : flowing k) (hG : PlaneGraph (sd k)) {F : WPField (sd k).r → PlaneRay}
    (hF : PlaneVersion (sd k) F) (z : ℂ) :
    ∀ᵐ h ∂plaw (sd k), RaySampleGood hk hG F (N32_3Fin.seeds z) h := by
  have hsm : ∀ θ : ℝ, ∃ L : PlaneField → Ray, N32_3Fin.Smp k z θ L := fun θ => by
    obtain ⟨L, -, hL, -⟩ := exists_ray_sample hk hF θ z
    refine ⟨L, ?_⟩
    have h1 : ordinarySample (plaw (sd k)) (.plane (sd k).r) k z θ id L :=
      ⟨fits_plane hk, ⟨aemeasurable_id, Measure.map_id⟩, hL⟩
    rw [sd_r hk] at h1
    exact h1
  obtain ⟨L, hL⟩ := hsm (π / 2)
  obtain ⟨R, hR⟩ := hsm (-π / 2)
  have hS := N32_3Fin.seeds_countable z
  have hfork : ∀ θ : ℝ, ∀ᵐ h ∂plaw (sd k), ∀ u ∈ N32_3Fin.seeds z,
      Fork (pth (N32_1Fin.rays F θ h) u) (pth (N32_1Fin.rays F θ h)) := fun θ =>
    (ae_ball_iff hS).2 fun u _ => N31_7Fin.forkStep hk hF θ u
  have hread : ∀ᵐ h ∂plaw (sd k), ∀ u ∈ N32_3Fin.seeds z, ∀ a b, Pr (cw a) (cw b) →
      lg hk hG (cw a) (cw b) ((N28_4Fin.nf (sd k).r u (π / 2 * (sd k).σ) h).part (cw b)) =
        (N32_1Fin.rays F (π / 2) h u).exitPath (cw a) :=
    (ae_ball_iff hS).2 fun u _ => ae_plane_local hk hG hF (π / 2) u
  have hread_neg : ∀ᵐ h ∂plaw (sd k), ∀ u ∈ N32_3Fin.seeds z, ∀ a b, Pr (cw a) (cw b) →
      lg hk hG (cw a) (cw b) ((N28_4Fin.nf (sd k).r u (-π / 2 * (sd k).σ) h).part (cw b)) =
        (N32_1Fin.rays F (-π / 2) h u).exitPath (cw a) :=
    (ae_ball_iff hS).2 fun u _ => ae_plane_local hk hG hF (-π / 2) u
  have hc : (N32_3Fin.seeds z ×ˢ ({π / 2, -π / 2} : Set ℝ)).Countable :=
    hS.prod ((countable_singleton _).insert _)
  obtain ⟨e, he⟩ := hc.exists_eq_range ⟨(z, π / 2), mem_insert _ _, mem_insert _ _⟩
  filter_upwards [N32_3Fin.good_ae hk hF hL hR, hfork (π / 2), hfork (-π / 2), hread,
    ae_pairLand hk hG hF Kn_countable Kn_valid (fun n => (e n).1) (fun n => (e n).2),
    ae_land_neg hk hG hF z, hread_neg] with h h1 h2 h3 h4 h5 h6 h7
  refine ⟨h1.world, fun θ hθ u hu => ?_, h4, h7, fun θ hθ a ha u hu hne => ?_, h6⟩
  · rcases hθ with rfl | rfl
    · exact h2 u hu
    · exact h3 u hu
  · have m1 : (a, θ) ∈ range e := he ▸ ⟨ha, hθ⟩
    have m2 : (u, π / 2) ∈ range e := he ▸ ⟨hu, mem_insert _ _⟩
    obtain ⟨i, hi⟩ := m1
    obtain ⟨j, hj⟩ := m2
    have hij : i ≠ j := fun hc => hne (hi.symm.trans (hc ▸ hj))
    have := h5 i j hij
    simp only [hi, hj] at this
    exact this

end IGBlueprint.Lib.N34_4
