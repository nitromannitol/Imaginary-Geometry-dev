import IGBlueprint.Lib.N69_2FinBnkGrf

/-!
# Node 69.2, `GoStep`: the image of the bank need not be simple

The bank `Z` in the cover is simple, its image `X` in the outward half-plane can touch itself. `go_down`, `go_up` and `go_free` ask for a simple `X`; here only the injectivity of `X` near the
time is used, which follows from the injectivity of the cover near a point (`loc_img`). **`go_free_loc`**: `go_free` without this hypothesis.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric
open scoped Real ComplexConjugate

namespace IGBlueprint.Lib.N69_2Fin

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N28_2Fin (Co neg)
open IGBlueprint.Lib.N59_1Fin (Meet Ahead arc_run arc_image Track clean clean_valid Over real_mem Loaded ball_conj)
open IGBlueprint.Lib.N65_4Fin (Spot turnAngle)
open IGBlueprint.Lib.N67_1Fin (Pic Both both_of co_comp co_move co_move_neg co_lift)
open IGBlueprint.Lib.N62_8Fin (Sample Carrier Reads)
open IGBlueprint.Lib.N62_4 (DiskRadii diskRadiiNest)
open IGBlueprint.Lib.N69_3Fin (toO)
open QuantumZipper (Hbar)

/-- The curve is injective near the time `t`. -/
def LocInj (X : Curve) (t : ℝ) : Prop := 0 < N1_1.Lc X ∧ ∃ ε > 0, InjOn X.run (Icc (t - ε) (t + ε) ∩ Icc 0 1)

section Arcs

variable {A X Z W : Curve} {F O : SphereMap} {t v t' : ℝ} {φ κ : ℝ → ℝ} {u : ℂ}

/-- A common outgoing piece at a finite point. -/
theorem co_ahead_loc (hX : LocInj X t) (hA : A.Simple) (ht : 0 ≤ t) (hv : 0 ≤ v) (hm : Ahead X A t v) (hh : X.run t ≠ pole) :
    Co (fun x => value (X.run x)) (fun x => value (A.run x)) t v := by
  obtain ⟨hl, δ, hδ, hi⟩ := hX
  obtain ⟨p₀, hp₀, q₀, hq₀, h₀⟩ := hm
  -- a short piece of `X`
  have hp : min p₀ (t + δ) ∈ Ioc t p₀ := ⟨lt_min hp₀.1 (by linarith), min_le_left _ _⟩
  obtain ⟨q, hq', h'⟩ := N67_1Fin.fwd_cut hl ht hq₀ hp₀ h₀.symm hp
  have hq : q ∈ Ioc v 1 := ⟨hq'.1, hq'.2.trans hq₀.2⟩
  have h := h'.symm
  set p := min p₀ (t + δ) with hpd
  have hp1 : p ∈ Ioc t 1 := ⟨hp.1, hp.2.trans hp₀.2⟩
  have hhB : A.run v ≠ pole := (arc_run h).1 ▸ hh
  obtain ⟨ε, hε, h1⟩ := fin_near A hhB
  obtain ⟨c, hc1, hc2⟩ := exists_between (lt_min hq.1 (show v < v + ε by linarith))
  obtain ⟨c', hc', e⟩ := N67_1Fin.fwd_cut (N67_1Fin.len_simple hA) hv hp1 hq h (c := c) ⟨hc1, hc2.le.trans (min_le_left _ _)⟩
  have hc'1 : c' ≤ 1 := hc'.2.trans hp1.2
  have hc'2 : c' ≤ t + δ := hc'.2.trans (min_le_right _ _)
  have hcq : c ≤ 1 := hc2.le.trans ((min_le_left _ _).trans hq.2)
  have him := arc_image ht hc'.1.le hc'1 hv hc1.le hcq e
  have inB : ∀ x ∈ Icc v c, A.run x ≠ pole := fun x hx => h1 _ ⟨by linarith [hx.1], hx.2.trans_lt (hc2.trans_le (min_le_right _ _))⟩
  have inA : ∀ x ∈ Icc t c', X.run x ≠ pole := fun x hx => by
    obtain ⟨y, hy, e⟩ := him.subset ⟨x, hx, rfl⟩
    exact e ▸ inB y hy
  have hK : ∀ x ∈ Icc t c', x ∈ Icc (t - δ) (t + δ) ∩ Icc 0 1 := fun x hx => ⟨⟨by linarith [hx.1], hx.2.trans hc'2⟩, ht.trans hx.1, hx.2.trans hc'1⟩
  exact co_arcs hc'.1 hc1 (fun x hx => (val_cont X (inA x hx)).continuousWithinAt) (fun x hx => (val_cont A (inB x hx)).continuousWithinAt) inA inB
    (fun x hx y hy e => hi (hK x hx) (hK y hy) e)
    (fun x hx y hy e => hA ⟨hv.trans hx.1, hx.2.trans hcq⟩ ⟨hv.trans hy.1, hy.2.trans hcq⟩ e) (arc_run h).1 him.subset

/-- A common incoming piece at a finite point. -/
theorem co_meet_loc (hX : LocInj X t) (hA : A.Simple) (ht : t ≤ 1) (hv : v ≤ 1) (hm : Meet X A t v) (hh : X.run t ≠ pole) :
    Co (neg fun x => value (X.run x)) (neg fun x => value (A.run x)) (-t) (-v) := by
  obtain ⟨hl, δ, hδ, hi⟩ := hX
  obtain ⟨a₀, ha₀, b₀, hb₀, h₀⟩ := hm
  -- a short piece of `X`
  have hat : max a₀ (t - δ) ∈ Ico a₀ t := ⟨le_max_left _ _, max_lt ha₀.2 (by linarith)⟩
  obtain ⟨b, hb', -, h', -⟩ := N67_1Fin.arc_cut' hl hb₀.2 ha₀.1 ha₀.2 ht h₀.symm hat
  set a := max a₀ (t - δ) with had
  have ha0 : 0 ≤ a := ha₀.1.trans hat.1
  have hb0 : 0 ≤ b := hb₀.1.trans hb'.1
  have h := h'.symm
  have hhB : A.run v ≠ pole := (arc_run h).2 ▸ hh
  obtain ⟨ε, hε, h1⟩ := fin_near A hhB
  obtain ⟨c, hc1, hc2⟩ := exists_between (max_lt hb'.2 (show v - ε < v by linarith))
  obtain ⟨c', hc', -, e2, -⟩ := N67_1Fin.arc_cut' (N67_1Fin.len_simple hA) hat.2 hb0 hb'.2 hv h (c := c) ⟨(le_max_left _ _).trans hc1.le, hc2⟩
  have hc0 : 0 ≤ c := hb0.trans ((le_max_left _ _).trans hc1.le)
  have him := arc_image (ha0.trans hc'.1) hc'.2.le ht hc0 hc2.le hv e2
  have inB : ∀ x ∈ Icc c v, A.run x ≠ pole := fun x hx => h1 _ ⟨by linarith [hx.1, (le_max_right b (v - ε)).trans_lt hc1], by linarith [hx.2]⟩
  have inA : ∀ x ∈ Icc c' t, X.run x ≠ pole := fun x hx => by
    obtain ⟨y, hy, e⟩ := him.subset ⟨x, hx, rfl⟩
    exact e ▸ inB y hy
  have flip : ∀ {p q x : ℝ}, x ∈ Icc (-q) (-p) → -x ∈ Icc p q := fun h => ⟨by linarith [h.2], by linarith [h.1]⟩
  have cc : ∀ {A : Curve} {p q : ℝ}, (∀ x ∈ Icc p q, A.run x ≠ pole) → ContinuousOn (fun x => value (A.run (-x))) (Icc (-q) (-p)) := fun {A p q} hn x hx =>
    (ContinuousAt.comp (g := fun x => value (A.run x)) (val_cont A (hn _ (flip hx))) continuous_neg.continuousAt).continuousWithinAt
  have hK : ∀ x ∈ Icc c' t, x ∈ Icc (t - δ) (t + δ) ∩ Icc 0 1 := fun x hx =>
    ⟨⟨((le_max_right a₀ (t - δ)).trans hc'.1).trans hx.1, by linarith [hx.2]⟩, (ha0.trans hc'.1).trans hx.1, hx.2.trans ht⟩
  exact co_arcs (α := fun x => X.run (-x)) (β := fun x => A.run (-x)) (p := -t) (q := -c') (p' := -v) (q' := -c) (by linarith [hc'.2]) (by linarith) (cc inA) (cc inB)
    (fun x hx => inA _ (flip hx)) (fun x hx => inB _ (flip hx)) (fun x hx y hy e => neg_injective (hi (hK _ (flip hx)) (hK _ (flip hy)) e))
    (fun x hx y hy e => neg_injective (hA ⟨hc0.trans (flip hx).1, (flip hx).2.trans hv⟩ ⟨hc0.trans (flip hy).1, (flip hy).2.trans hv⟩ e))
    (by show X.run (- -t) = A.run (- -v); rw [neg_neg, neg_neg]; exact (arc_run h).2) (by
      rintro _ ⟨x, hx, rfl⟩
      obtain ⟨y, hy, e⟩ := him.subset ⟨-x, flip hx, rfl⟩
      exact ⟨-y, ⟨by linarith [hy.2], by linarith [hy.1]⟩, by show A.run (- -y) = _; rw [neg_neg]; exact e⟩)

/-- **The image of a simple curve under the cover** is injective near every time. -/
theorem loc_img (hu : u ∈ H) (hZ : Z.Simple) (p : Pic (coverOut u) Z φ) (sp : StrictMonoOn φ (Icc 0 1)) (ht : t ∈ Ioo (0 : ℝ) 1) (h0 : Z.run t ≠ pt 0) :
    LocInj (Z.map (coverOut u)) (φ t) := by
  obtain ⟨O, hO, hi⟩ := N59_2Fin.loc_inj hu h0
  obtain ⟨ε, hε, h1⟩ := Metric.mem_nhds_iff.1 (inter_mem ((N17_2Window.continuous_run Z).continuousAt.preimage_mem_nhds hO) (Icc_mem_nhds ht.1 ht.2))
  have hb : Icc (t - ε / 2) (t + ε / 2) ⊆ Z.run ⁻¹' O ∩ Icc 0 1 := fun x hx => h1 (by
    rw [Real.ball_eq_Ioo]; exact ⟨by linarith [hx.1], by linarith [hx.2]⟩)
  have ha : t - ε / 2 ∈ Icc (0 : ℝ) 1 := (hb ⟨le_rfl, by linarith⟩).2
  have hc : t + ε / 2 ∈ Icc (0 : ℝ) 1 := (hb ⟨by linarith, le_rfl⟩).2
  have htI : t ∈ Icc (0 : ℝ) 1 := ⟨ht.1.le, ht.2.le⟩
  have h2 : φ (t - ε / 2) < φ t := sp ha htI (by linarith)
  have h3 : φ t < φ (t + ε / 2) := sp htI hc (by linarith)
  have hs := intermediate_value_Icc (show t - ε / 2 ≤ t + ε / 2 by linarith) (p.cts.mono fun x hx => (hb hx).2)
  refine ⟨p.len, min (φ t - φ (t - ε / 2)) (φ (t + ε / 2) - φ t), lt_min (by linarith) (by linarith), ?_⟩
  have m1 := min_le_left (φ t - φ (t - ε / 2)) (φ (t + ε / 2) - φ t)
  have m2 := min_le_right (φ t - φ (t - ε / 2)) (φ (t + ε / 2) - φ t)
  rintro x ⟨hx, -⟩ y ⟨hy, -⟩ e
  obtain ⟨x', hx', rfl⟩ := hs (show x ∈ Icc _ _ from ⟨by linarith [hx.1], by linarith [hx.2]⟩)
  obtain ⟨y', hy', rfl⟩ := hs (show y ∈ Icc _ _ from ⟨by linarith [hy.1], by linarith [hy.2]⟩)
  rw [p.run x' (hb hx').2, p.run y' (hb hy').2] at e
  rw [hZ (hb hx').2 (hb hy').2 (hi (hb hx').1 (hb hy').1 e)]

/-- **Down.** -/
theorem go_down_loc (hZ : Z.Simple) (hT : (W.map O).Simple) (hX : LocInj (Z.map F) (φ t)) (hA : A.Simple) (p : Pic F Z φ) (sp : StrictMonoOn φ (Icc 0 1))
    (q : Pic O W κ) (sq : StrictMonoOn κ (Icc 0 1)) (ht : t ∈ Ioo (0 : ℝ) 1) (hv : v ∈ Ioo (0 : ℝ) 1) (ht' : t' ≤ 1) (h1 : Z.run t ≠ pole) (h2 : F (Z.run t) ≠ pole)
    (hm : Meet Z (W.map O) t (κ v)) (hx : Meet (Z.map F) A (φ t) t') :
    Co (neg fun r => value (A.run r)) (neg fun r => value (F (O (W.run r)))) (-t') (-v) := by
  have hr : Z.run t = (W.map O).run (κ v) := by obtain ⟨a, -, b, -, e⟩ := hm; exact (arc_run e).2
  have hκ := (q.inner sq hv).2.le
  have hφ := (p.inner sp ht).2.le
  have a1 := co_comp (onFin F) (co_meet hZ hT ht.2.le hκ hm h1)
  have a2 := co_move_neg (both_up p sp ht h1) (both_lo (F := F) q sq hv (hr ▸ h1)).symm a1
  have a3 := co_meet_loc hX hA hφ ht' hx (by rw [p.run t ⟨ht.1.le, ht.2.le⟩]; exact h2)
  exact a3.symm.trans a2

/-- **Up.** -/
theorem go_up_loc (hZ : Z.Simple) (hT : (W.map O).Simple) (hX : LocInj (Z.map F) (φ t)) (hA : A.Simple) (p : Pic F Z φ) (sp : StrictMonoOn φ (Icc 0 1))
    (q : Pic O W κ) (sq : StrictMonoOn κ (Icc 0 1)) (ht : t ∈ Ioo (0 : ℝ) 1) (hv : v ∈ Ioo (0 : ℝ) 1) (ht' : 0 ≤ t') (h1 : Z.run t ≠ pole) (h2 : F (Z.run t) ≠ pole)
    (hr : Z.run t = (W.map O).run (κ v)) {N : Set ℂ} (hN : N ∈ 𝓝 (value (Z.run t))) (hi : InjOn (onFin F) N) (hx : Ahead (Z.map F) A (φ t) t')
    (hc : Co (fun r => value (A.run r)) (fun r => value (F (O (W.run r)))) t' v) : Ahead Z (W.map O) t (κ v) := by
  have hκ := q.inner sq hv
  have hφ := p.inner sp ht
  have h3 : (W.map O).run (κ v) ≠ pole := hr ▸ h1
  have a3 := co_ahead_loc hX hA hφ.1.le ht' hx (by rw [p.run t ⟨ht.1.le, ht.2.le⟩]; exact h2)
  have a2 := co_move (both_up p sp ht h1).symm (both_lo (F := F) q sq hv h3) (a3.trans hc)
  exact ahead_co hZ hT ⟨ht.1.le, ht.2⟩ ⟨hκ.1.le, hκ.2⟩ h1 h3 (co_lift (val_cont Z h1) (val_cont _ h3) (congrArg value hr) hN hi a2)

end Arcs

variable {y ρ : ℝ} {K : ℝ} {u : ℂ} {a : Arrival} {i : ℕ} {Ψ : SphereMap} {S : Curve} {l : ℝ} {s : Side}
variable {k : ℝ} {C : Set Sample} {G : ∀ d : DiskRadii, Word × Fld (diskRadiiNest d).middle.inside → Curve}
  {Q : ∀ d : DiskRadii, (ℕ → ℝ) × Curve → Curve} {E : ∀ d : DiskRadii, (ℕ → ℝ) × HField → Fld (diskRadiiNest d).middle.inside}
  {A Z W S' T : Curve} {t v t' y₁ r r' : ℝ} {φ κ : ℝ → ℝ} {m : ℕ} {σ : Side}

/-- **The step at a free real point**; the image of the bank need not be simple. -/
theorem go_free_loc (hk : 0 < a.k) (hC : Loaded a.k C G Q E) (hu : u ∈ H) (hS : StemGood u a S l) (hU : Unfold u a S l Ψ) (hbv : a.b.valid) (hsv : (stp a i).valid)
    (hi : i ≤ a.index.natAbs) (hZ : Z.Simple) (hW : W.Simple) (hWc : W.trace ⊆ closure half) (hT : (W.map (outF a i Ψ)).Simple)
    (p : Pic (coverOut u) Z φ) (sp : StrictMonoOn φ (Icc 0 1)) (q : Pic (outF a i Ψ) W κ) (sq : StrictMonoOn κ (Icc 0 1))
    (hB : Track C a.k s.θ (clean (stp a i)) (shift (ofV a i) (s.θ * chi a.k)) 0 (Curve.const (realPt 0)) W)
    (hA : Spot C a.k (turnAngle s σ m) (clean a.b) (shift a.h (turnAngle s σ m * chi a.k)) r S' A σ t' y₁)
    (hm1 : Meet (Z.map (coverOut u)) A (φ t) t') (hm2 : Ahead (Z.map (coverOut u)) A (φ t) t') (hlap : σ.sign * lapOf (Z.run t) ∈ Ioo (-(m + 1 : ℝ)) (-m))
    (ht : t ∈ Ioo (0 : ℝ) 1) (hv : v ∈ Ioo (0 : ℝ) 1) (hZt : Z.run t ≠ pole) (hZ0 : Z.run t ≠ pt 0) (hr1 : coverOut u (Z.run t) = realPt y₁)
    (hf : fin a i y) (hy : W.run v = realPt y) (hy0 : y ≠ 0) (hout : imR a i y ∉ Icc (a.port .left) (a.port .right))
    (hm : Meet Z (W.map (outF a i Ψ)) t (κ v)) : Ahead Z (W.map (outF a i Ψ)) t (κ v) := by
  have hz := hS.slit
  have hg := gap_ne (i := i) hz.mid
  have htI : t ∈ Icc (0 : ℝ) 1 := ⟨ht.1.le, ht.2.le⟩
  have hvI : v ∈ Icc (0 : ℝ) 1 := ⟨hv.1.le, hv.2.le⟩
  have hrun : Z.run t = (W.map (outF a i Ψ)).run (κ v) := by obtain ⟨a, -, b, -, e⟩ := hm; exact (N59_1Fin.arc_run e).2
  -- the lap and the turns
  obtain ⟨τ, hτ, hFτ⟩ := lap_free hU hf hout
  have hZτ : Z.run t = lapAt τ := by rw [hrun, q.run v hvI, hy, hFτ]
  rw [hZτ, lapOf_lap] at hlap
  obtain ⟨n1, n2, n3⟩ := turn_of hlap
  obtain ⟨-, hturn⟩ := turn_lap hz hS.lap hi hg hU hτ hFτ n1
  have hside := side_lap hS hU hi hf hout hy0 hτ hFτ
  have hs0 : 0 < σ.sign * (y - 0) := by
    cases σ
    · rw [ite_eq_right (fun h => by cases n3.1 h)] at hside
      show 0 < (-1 : ℝ) * _; linarith
    · rw [ite_eq_left (n3.2 rfl)] at hside
      show 0 < (1 : ℝ) * _; linarith
  -- the outward chart
  obtain ⟨y₀, M, η, ρ₀, hρ₀, e0, hM₀, hM0, hb₀, hη₀, hre₀⟩ := exists_mov hz hg hf hout
  obtain ⟨Θ, ρ, hρ, gl⟩ := exists_glo hM₀ hρ₀
  have hsb : ball (y₀ : ℂ) ρ ⊆ ball (y₀ : ℂ) ρ₀ := ball_subset_ball hρ.2
  have hM := hM₀.small hρ.2
  have hyb : (y₀ : ℂ) ∈ ball (y₀ : ℂ) ρ := mem_ball_self hρ.1
  have hWcl : ∀ r ∈ Icc (0 : ℝ) 1, W.run r ∈ closure half := fun r hr => hWc (mem_image_of_mem _ hr)
  have hout' : ∀ r ∈ Icc (0 : ℝ) 1, coverOut u (outF a i Ψ (W.run r)) = toO a i (W.run r) := fun r hr => mt_out hS hU (hWcl r hr)
  obtain rfl : y₁ = y₀ := by
    refine N43_3Fin.realPt_injective (hr1.symm.trans (Eq.trans ?_ e0))
    rw [hrun, q.run v hvI, hout' v hvI, hy]
  have hFre : Fre a i M y₁ ρ (turnN a i y) := ⟨hg, fun z hz => hb₀ z (hsb hz), fun x hx => hre₀ x (hsb hx)⟩
  have hseen : Seen a.k M η y₁ ρ (shift a.h (turnAngle s σ m * chi a.k)) (shift (ofV a i) (s.θ * chi a.k)) :=
    seen_out hz hg hM hFre.back (c := fullTurn * turnN a i y) (fun z hz => hη₀ z ⟨hsb hz.1, hz.2⟩) (by
      rw [hturn, n2]; unfold turnAngle fullTurn; ring)
  have hΘ : Θ (W.run v) = realPt y₁ := by
    have := gl.back y₁ hyb
    rw [hM.eq hyb, hM0] at this
    rw [hy]; exact this
  -- the maps agree along the walk
  have hag : ∀ᶠ r in 𝓝 v, coverOut u (outF a i Ψ (W.run r)) = Θ (W.run r) := by
    filter_upwards [near_seen gl hρ.1 hΘ, Icc_mem_nhds hv.1 hv.2] with r hr hrI
    obtain ⟨z, hz1, hz2, hz3⟩ := hr
    have h1 : M z ∈ Hbar := N10_8Fin.mem_closed.1 (hz3 ▸ hWcl r hrI)
    rw [hout' r hrI, hz2, hz3, hFre.back z hz1 (hM.low hz1 h1)]
  obtain ⟨θ, pθ, sθ⟩ := N67_1Fin.inj_pic gl.cont gl.inj hW
  have hWΘ := N67_1Fin.simple_map hW gl.cont gl.inj
  have B1 : Both (fun r => value (coverOut u (outF a i Ψ (W.run r)))) (fun r => value ((W.map Θ).run r)) v (θ v) :=
    (both_ev (hag.mono fun r h => congrArg value h)).trans (both_fin pθ sθ hv)
  have hθ := pθ.inner sθ hv
  have hAt : A.run t' ≠ pole := by rw [hA.real]; exact OnePoint.coe_ne_infty _
  have hWt : (W.map Θ).run (θ v) ≠ pole := by rw [pθ.run v hvI, hΘ]; exact OnePoint.coe_ne_infty _
  have hFt : coverOut u (Z.run t) ≠ pole := by rw [hr1]; exact OnePoint.coe_ne_infty _
  -- down
  have hX := loc_img hu hZ p sp ht hZ0
  have h1 := go_down_loc hZ hT hX hA.simple p sp q sq ht hv hA.time.2.le hZt hFt hm hm1
  have h2 := meet_co hA.simple hWΘ ⟨hA.time.1, hA.time.2.le⟩ ⟨hθ.1, hθ.2.le⟩ hAt hWt (h1.trans B1.inc)
  have h3 : MeetF Θ A W t' v := by
    obtain ⟨a₁, ha₁, b₁, hb₁, e⟩ := h2
    obtain ⟨b₂, hb₂, rfl⟩ : b₁ ∈ θ '' Icc 0 1 := by
      have := intermediate_value_Icc zero_le_one pθ.cts
      rw [pθ.zero, pθ.one] at this; exact this ⟨hb₁.1, hb₁.2.le.trans hθ.2.le⟩
    have h4 : b₂ < v := (sθ.lt_iff_lt hb₂ hvI).1 hb₁.2
    exact ⟨a₁, ha₁, b₂, ⟨hb₂.1, h4⟩, e.trans (pθ.part _ _ hb₂.1 h4.le hv.2.le)⟩
  -- the comparison
  obtain ⟨p₁, hp₁, q₁, hq₁, e⟩ := mov_spot hk hC hρ.1 hM gl hA hB hv (by rw [hM0]; exact hs0) hseen (chg_out hbv hsv hρ.1 hM hFre)
    (read_out hbv hsv hρ.1 hM hFre (by rw [hturn, n2])) h3
  have hq₁I : q₁ ∈ Icc (0 : ℝ) 1 := ⟨hv.1.le.trans hq₁.1.le, hq₁.2⟩
  have h5 : Ahead A (W.map Θ) t' (θ v) := ⟨p₁, hp₁, θ q₁, ⟨sθ hvI hq₁I hq₁.1, (pθ.mem hq₁I).2⟩, e.trans (pθ.part _ _ hv.1.le hq₁.1.le hq₁.2).symm⟩
  have h6 := (co_ahead hA.simple hWΘ hA.time.1.le hθ.1.le h5 hAt).trans B1.out.symm
  -- up
  obtain ⟨O, hO, hi⟩ := N59_2Fin.loc_inj hu hZ0
  have hco := N59_2Fin.continuousAt_coverOut hu hZ0
  have hN : {x : Sph | x ∈ O ∧ coverOut u x ≠ pole} ∈ 𝓝 (Z.run t) := inter_mem hO (hco.preimage_mem_nhds (isOpen_ne.mem_nhds hFt))
  have hN' : (fun ζ : ℂ => pt ζ) ⁻¹' {x : Sph | x ∈ O ∧ coverOut u x ≠ pole} ∈ 𝓝 (value (Z.run t)) := by
    refine OnePoint.continuous_coe.continuousAt.preimage_mem_nhds ?_
    rw [show ((value (Z.run t) : ℂ) : OnePoint ℂ) = Z.run t from fin_val hZt]; exact hN
  refine go_up_loc hZ hT hX hA.simple p sp q sq ht hv hA.time.1.le hZt hFt hrun hN' (fun x hx x' hx' e => ?_) hm2 h6
  have h7 : coverOut u (pt x) = coverOut u (pt x') := by rw [← fin_val hx.2, ← fin_val hx'.2]; exact congrArg pt e
  exact OnePoint.coe_injective (hi hx.1 hx'.1 h7)

end IGBlueprint.Lib.N69_2Fin
