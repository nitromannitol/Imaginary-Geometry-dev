import IGBlueprint.Lib.N53_1FinSBnk
import IGBlueprint.Lib.N53_1FinHPth

/-!
# Node 53.1, `SideStep`: the past is on the correct side of each arm

`Arr.early`: before the arm comes to its wall. `Arr.late`: on the wall. **`Arr.bank`**: the clause `BankSide` for the arm of the side `e`.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric
open scoped Real

namespace IGBlueprint.Lib.N53_1Fin

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N48_4Fin
open IGBlueprint.Lib.N29_1 (ProperLine upSet downSet)
open IGBlueprint.Lib.N29_5Fin hiding exists_incident cell_of_incident Below.refl
open IGBlueprint.Lib.N29_7Fin (LiftOK mem_clH)
open IGBlueprint.Lib.N46_2Fin (slit_spec pt_val)

variable {p : Seed} {d : Walls} {Λ : Set Lens} {B : Lens → Curve} {φ : Lens → ℝ → ℝ} {S : ℝ → ℂ} {l l' : Lens} {s₀ : ℝ} {A : Curve} {b : Side → ℝ → ℂ} {T : Side → ℝ}

/-- The points of the two paths. -/
def bpts (b : Side → ℝ → ℂ) : Set ℂ := {z | ∃ e, ∃ t ≥ 0, z = b e t}

namespace Arr

variable (M : Arr p d l A b T) (L : Loc p d Λ B φ S l s₀)
include M L

/-- **Before the arm comes to its wall.** -/
theorem early (hA : A.trace = (B l).run '' Icc 0 s₀) {e : Side} {F : ℂ → ℂ} {δ y₀ : ℝ} {k : ℝ → ℝ} {D : Set Sph} {I : Set ℝ} (hF : Sm F δ (b e) k y₀ D)
    (hkc : Continuous k) (hD : ∀ z, pt z ∈ D → z ∉ bpts b) (hI : ∀ x' : ℝ, |x'| < δ → y₀ + x' ∈ I) (h1 : k y₀ ∈ Ioo 0 (T e)) (h2 : b e (k y₀) ∈ points l.dom) :
    (Ori e k I → ∃ z, pt z ∈ D ∧ z ∈ ps S (φ l s₀)) ∧ (Ori (ot e) k I → ∃ z, pt z ∈ D ∧ z ∉ ps S (φ l s₀)) := by
  have hF0 : F 0 = b e (k y₀) := by have := hF.real 0; rwa [Complex.ofReal_zero, add_zero] at this
  obtain ⟨δ₁, a1, a2, a3⟩ := near_of hF.pos hF.cont l.dom.isOpen (by rw [hF0]; exact h2)
  obtain ⟨δ₂, b1, b2⟩ := Metric.eventually_nhds_iff_ball.1 ((hkc.comp (continuous_const.add continuous_id : Continuous fun x' : ℝ => y₀ + x')).continuousAt.eventually_mem
    (Ioo_mem_nhds (show (0:ℝ) < k (y₀ + 0) by rw [add_zero]; exact h1.1) (show k (y₀ + 0) < T e by rw [add_zero]; exact h1.2)))
  set η := min δ₁ δ₂ with hη
  have hη0 : 0 < η := lt_min a1 b1
  have G := hF.mono hη0 ((min_le_left _ _).trans a2)
  have hdom : ∀ z ∈ Hd η, F z ∈ points l.dom := fun z hz => a3 z (hdsub' (min_le_left _ _) hz)
  have hbk : ∀ z ∈ Hd η, l.liftMap (bk l (F z)) = F z ∧ bk l (F z) ∈ H := fun z hz =>
    ⟨(bk_mem (dom_cl L.ok (hdom z hz))).2, (dom_iff L.ok (dom_cl L.ok (hdom z hz))).2 (hdom z hz)⟩
  have hbd := bk_diff L.ok
  have fl : Flp (fun t => bk l (b e t)) (T e) (fun z => bk l (F z)) η (fun x' => k (y₀ + x')) := by
    refine ⟨hη0, hbd.continuousOn.comp G.cont hdom, hbd.comp G.diff fun z hz => hdom z (hd_sub hz), fun z hz w hw h => ?_, fun z hz => (hbk z hz).2, fun x hx => ⟨?_, ?_⟩⟩
    · refine G.inj hz hw ?_
      have h : bk l (F z) = bk l (F w) := h
      rw [← (hbk z (hd_sub hz)).1, h, (hbk w (hd_sub hw)).1]
    · exact b2 x (by rw [mem_ball_zero_iff, Real.norm_eq_abs]; exact hx.trans_le (min_le_right _ _))
    · show bk l (F x) = _; rw [G.real x]
  have hoff : ∀ s, ∀ t ∈ Icc 0 (T s), bk l (b s t) ∉ (fun z => bk l (F z)) '' halfDisk η := by
    rintro s t ht ⟨z, hz, h⟩
    have h : bk l (F z) = bk l (b s t) := h
    refine hD (F z) (G.mem z hz) ⟨s, t, ht.1, ?_⟩
    rw [← (hbk z (hd_sub hz)).1, h, (bk_mem (M.mem s t ht)).2]
  obtain ⟨g1, g2⟩ := M.side e _ η _ fl hoff
  have hor : ∀ s, Ori s k I → Ori s (fun x' => k (y₀ + x')) (Ioo (-η) η) := fun s h => by
    exact h.comp (σ := id) (J := univ) (strictMono_id.strictMonoOn _) (mapsTo_univ _ _) fun x' hx' => hI x' (hx'.trans_le ((min_le_left _ _).trans a2))
  have q1 : ∀ z ∈ halfDisk η, exchange (pt (bk l (F z))) ∈ A.trace → F z ∈ ps S (φ l s₀) := fun z hz h => by
    rw [← (hbk z (hd_sub hz)).1]; exact L.of_run (hA ▸ h)
  have q2 : ∀ z ∈ halfDisk η, exchange (pt (bk l (F z))) ∉ A.trace → F z ∉ ps S (φ l s₀) := fun z hz h h' => by
    rw [← (hbk z (hd_sub hz)).1] at h'; exact h (hA ▸ L.to_run' (hbk z (hd_sub hz)).2 h')
  refine ⟨fun h => ?_, fun h => ?_⟩
  · have h := hor _ h
    cases e
    · obtain ⟨z, hz, h3⟩ := g2 h
      exact ⟨F z, G.mem z hz, q1 z hz (h3.2 rfl)⟩
    · obtain ⟨z, hz, h3⟩ := g1 h
      exact ⟨F z, G.mem z hz, q1 z hz (h3.2 rfl)⟩
  · have h := hor _ h
    cases e
    · obtain ⟨z, hz, h3⟩ := g1 h
      exact ⟨F z, G.mem z hz, q2 z hz fun h => absurd (h3.1 h) (by decide)⟩
    · obtain ⟨z, hz, h3⟩ := g2 h
      exact ⟨F z, G.mem z hz, q2 z hz fun h => absurd (h3.1 h) (by decide)⟩

/-- **On the wall.** -/
theorem late (hA : A.trace = (B l).run '' Icc 0 s₀) {e : Side} {F : ℂ → ℂ} {δ y₀ : ℝ} {k σ : ℝ → ℝ} {D : Set Sph} {I : Set ℝ} (hF : Sm F δ (b e) k y₀ D)
    (hD : ∀ z, pt z ∈ D → z ∉ bpts b) (hI : ∀ x' : ℝ, |x'| < δ → y₀ + x' ∈ I) (hkI : MapsTo k I (Ici (T e)))
    (c1 : ContinuousOn σ (Ici (T e))) (c2 : StrictMonoOn σ (Ici (T e))) (c3 : ∀ r ≥ T e, b e r = wlin p d e (σ r)) (c4 : Tendsto σ atTop atTop)
    (h1 : σ (T e) < σ (k y₀)) (h2 : wlin p d e (σ (k y₀)) ∉ range (wlin p d (ot e))) (h3 : wlin p d e (σ (k y₀)) ∉ range (nx (wallLines p d).1 (wallLines p d).2 e)) :
    (Ori e k I → ∃ z, pt z ∈ D ∧ z ∈ ps S (φ l s₀)) ∧ (Ori (ot e) k I → ∃ z, pt z ∈ D ∧ z ∉ ps S (φ l s₀)) := by
  have hTe := M.pos e
  have hIy : y₀ ∈ I := by have := hI 0 (by simpa using hF.pos); rwa [add_zero] at this
  have hF0 : F 0 = wlin p d e (σ (k y₀)) := by have := hF.real 0; rwa [Complex.ofReal_zero, add_zero, c3 _ (hkI hIy)] at this
  -- the wall after the landing point is on the arm
  have hsur : ∀ q, σ (T e) ≤ q → wlin p d e q ∈ bpts b := fun q hq => by
    obtain ⟨t', h6⟩ := (c4.eventually_ge_atTop q).exists_forall_of_atTop
    obtain ⟨t, ht, h8⟩ := intermediate_value_Icc (le_max_right t' (T e)) (c1.mono fun r hr => hr.1) ⟨hq, h6 (max t' (T e)) (le_max_left _ _)⟩
    exact ⟨e, t, hTe.le.trans ht.1, by rw [c3 t ht.1, h8]⟩
  have o1 : IsOpen (range (wlin p d (ot e)) ∪ wlin p d e '' Iic (σ (T e)))ᶜ :=
    ((N40_4Fin.isClosed_rg (L.line _)).union (line_closed (L.line e) _ isClosed_Iic)).isOpen_compl
  obtain ⟨η, a1, a2, a3⟩ := near_of hF.pos hF.cont o1 (by
    rw [hF0]
    rintro (h | ⟨q, hq, h⟩)
    · exact h2 h
    · have := (L.line e).inj h
      rw [this] at hq; exact absurd hq (not_le.2 h1))
  have G := hF.mono a1 a2
  have hoff : ∀ z ∈ halfDisk η, F z ∉ range (wlin p d e) := by
    rintro z hz ⟨q, hq⟩
    rcases le_total q (σ (T e)) with h | h
    · exact a3 z (hd_sub hz) (.inr ⟨q, h, hq⟩)
    · exact hD _ (G.mem z hz) (hq ▸ hsur q h)
  have hoff' : ∀ z ∈ Hd η, F z ∉ range (wlin p d (ot e)) := fun z hz h => a3 z hz (.inl h)
  have hI' : ∀ x' : ℝ, |x'| < η → y₀ + x' ∈ I := fun x' hx' => hI x' (hx'.trans_le a2)
  have hκ : ∀ x : ℝ, |x| < η → F x = wl (wallLines p d).1 (wallLines p d).2 e ((fun x => σ (k (y₀ + x))) x) := fun x hx => by
    rw [hF.real x, c3 _ (hkI (hI' x hx))]; rfl
  have hP0 : F 0 ∈ ps S (φ l s₀) := by
    rw [hF0, ← c3 _ (hkI hIy)]; exact M.arms L hA e (hTe.le.trans (hkI hIy))
  have R := L.R
  refine ⟨fun h => ?_, fun h => ?_⟩
  · obtain ⟨δ', d1, d2, d3⟩ := run_gap R.str a1 G.cont G.diff G.inj e hoff hκ (by rw [hF0]; exact h2) (by rw [hF0]; exact h3) (h.comp c2 hkI hI')
    have G' := G.mono d1 d2
    obtain ⟨z, hz, h4⟩ := L.vis d1 G'.cont G'.diff G'.inj d3 (fun x hx => by
      have k1 : F x ∈ range (wlin p d e) := ⟨_, (hκ x (hx.trans_le d2)).symm⟩
      have k2 := hoff' x (hd_real (hx.trans_le d2))
      cases e
      · exact ⟨.inr k1, fun h => k2 h.1⟩
      · exact ⟨.inl k1, fun h => k2 h.2⟩) hP0
    exact ⟨F z, G'.mem z hz, h4⟩
  · by_contra hcon
    push Not at hcon
    have hm : MapsTo F (halfDisk η) (Gap (wallLines p d).1.pos (wallLines p d).2.pos) := fun z hz => by
      rcases closed_cases L.la L.lc (L.sub_closed (hcon _ (G.mem z hz))) with h4 | ⟨s, h4⟩
      · exact h4
      · exfalso
        have k1 := hoff z hz
        have k2 := hoff' z (hd_sub hz)
        cases e <;> cases s
        exacts [k1 h4, k2 h4, k2 h4, k1 h4]
    obtain ⟨δ', d1, d2, d3⟩ := gap_run R.str.la R.str.lc R.str.h1 R.str.h2 a1 G.cont G.diff G.inj hm e hκ fun x hx => hoff' x (hd_real hx)
    exact Ori.absurd d1 d3 ((h.comp c2 hkI hI').mono (Ioo_subset_Ioo (by linarith) d2))

/-- **The past is on the side `e` of the arm `e`.** -/
theorem bank (hA : A.trace = (B l).run '' Icc 0 s₀) {a : OffRay} {e : Side} (ha : a.u = b e) : BankSide a (bpts b) (ps S (φ l s₀)) e.sign := by
  intro t₁ t₂ h0 h12 hinj x r hr hrx hD
  set c := N28_2Fin.arc a.u t₁ t₂ with hc
  have C : Arc c (b e) t₁ t₂ := ha ▸ arc_arc (ha ▸ M.cont e) h12 hinj
  obtain ⟨k, k1, k2, k3, -⟩ := exists_clock C
  obtain ⟨m1, m2⟩ := clock_mono C k1 k2 k3
  set I := Ioo (x - r) (x + r) with hI
  have hx0 : x ≠ 0 := fun h => by rw [h, abs_zero] at hrx; linarith
  set D := bankDisk c x r with hDd
  have hDB : ∀ z, pt z ∈ D → z ∉ bpts b := fun z hz h => by
    obtain ⟨z', h1, h2⟩ := hD hz
    exact h1 (OnePoint.coe_injective h2 ▸ h)
  have oriP : 0 < x → StrictMonoOn k I := fun h => m1.mono fun y hy => by
    rw [abs_of_pos h] at hrx; exact mem_Ici.2 (by linarith [hy.1])
  have oriN : x < 0 → StrictAntiOn k I := fun h => m2.mono fun y hy => by
    rw [abs_of_neg h] at hrx; exact mem_Iic.2 (by linarith [hy.2])
  have ori1 : 0 < e.sign * x → Ori e k I := fun h => by
    cases e <;> simp only [Side.sign] at h
    · exact oriN (by linarith)
    · exact oriP (by linarith)
  have ori2 : ¬ 0 < e.sign * x → Ori (ot e) k I := fun h => by
    cases e <;> simp only [Side.sign] at h
    · exact oriP (lt_of_le_of_ne (by linarith) hx0.symm)
    · exact oriN (lt_of_le_of_ne (by linarith) hx0)
  have hkin : InjOn k I := by
    rcases lt_or_gt_of_ne hx0 with h | h
    exacts [(oriN h).injOn, (oriP h).injOn]
  -- one point of the half disk is enough
  have key : (Ori e k I → ∃ z, pt z ∈ D ∧ z ∈ ps S (φ l s₀)) ∧ (Ori (ot e) k I → ∃ z, pt z ∈ D ∧ z ∉ ps S (φ l s₀)) := by
    by_cases hT : ∃ y ∈ I, k y < T e
    · obtain ⟨y, hy, h1⟩ := hT
      obtain ⟨y', hy', h2, h3⟩ : ∃ y' ∈ I, y' ≠ y ∧ k y' < T e := by
        have h4 : ∀ᶠ y' in 𝓝[≠] y, y' ∈ I ∧ k y' < T e := nhdsWithin_le_nhds (Filter.Eventually.and (isOpen_Ioo.mem_nhds hy) (k1.continuousAt.eventually_lt continuousAt_const h1))
        obtain ⟨y', h5, h6⟩ := (h4.and self_mem_nhdsWithin).exists
        exact ⟨y', h5.1, h6, h5.2⟩
      have h4 : k y ≠ k y' := fun h => h2 (hkin hy hy' h).symm
      obtain ⟨t, ht, h5⟩ := M.dens e (min (k y) (k y')) (max (k y) (k y')) (le_min (h0.trans (k2 y).1.1) (h0.trans (k2 y').1.1)) (min_lt_max.2 h4) (max_le h1.le h3.le)
      obtain ⟨y₀, hy₀, rfl⟩ := clock_ivt k1.continuousOn hy hy' ht
      obtain ⟨δ, hF, hF'⟩ := exists_sm C k2 hy₀
      exact M.early L hA hF k1 hDB hF' ⟨(le_min (h0.trans (k2 y).1.1) (h0.trans (k2 y').1.1)).trans_lt ht.1, ht.2.trans_le (max_le h1.le h3.le)⟩ h5
    · push Not at hT
      obtain ⟨σ, c1, c2, c3, c4⟩ := M.clock L e
      have hy : x ∈ I := ⟨by linarith, by linarith⟩
      have hy' : x + r / 2 ∈ I := ⟨by linarith, by linarith⟩
      have h4 : σ (k x) ≠ σ (k (x + r / 2)) := fun h => by
        have := hkin hy hy' (c2.injOn (hT _ hy) (hT _ hy') h); linarith
      obtain ⟨t, ht, g1, g2⟩ := good_dense L.R.str e (min_lt_max.2 h4)
      obtain ⟨y₀, hy₀, rfl⟩ := clock_ivt (g := fun y => σ (k y)) (c1.comp k1.continuousOn hT) hy hy' ht
      obtain ⟨δ, hF, hF'⟩ := exists_sm C k2 hy₀
      have hle : ∀ y ∈ I, σ (T e) ≤ σ (k y) := fun y hy => c2.monotoneOn self_mem_Ici (hT y hy) (hT y hy)
      exact M.late L hA hF hDB hF' hT c1 c2 c3 c4 ((le_min (hle _ hy) (hle _ hy')).trans_lt ht.1) g1 g2
  -- the half disk is on one side of the frontier
  obtain ⟨hE, -⟩ := slit_spec C.simple C.off
  have hpre : IsPreconnected D := by
    refine (hd_conv r).isPreconnected.image _ (hE.1.2.2.2.1.comp ?_ fun z hz => ⟨z + x, ?_, rfl⟩)
    · exact (OnePoint.continuous_coe.comp (continuous_id.add continuous_const)).continuousOn
    · have : 0 < z.im := hz.1
      show 0 < (z + (x : ℂ)).im
      simpa using this
  have hcl := L.closed
  have hdic : D ⊆ pt '' interior (ps S (φ l s₀)) ∨ D ⊆ pt '' (ps S (φ l s₀))ᶜ := by
    refine hpre.subset_or_subset (OnePoint.isOpenEmbedding_coe.isOpenMap _ isOpen_interior) (OnePoint.isOpenEmbedding_coe.isOpenMap _ hcl.isOpen_compl) ?_ fun y hy => ?_
    · rw [Set.disjoint_left]
      rintro _ ⟨w, hw, rfl⟩ ⟨w', hw', h3⟩
      exact hw' (OnePoint.coe_injective h3 ▸ interior_subset hw)
    · obtain ⟨w, hw, rfl⟩ := hD hy
      by_cases h : w ∈ ps S (φ l s₀)
      · refine .inl ⟨w, ?_, rfl⟩
        by_contra h'
        exact hw (M.bdry L hA ⟨subset_closure h, h'⟩)
      · exact .inr ⟨w, h, rfl⟩
  constructor
  · intro h
    by_contra hn
    obtain ⟨z, h1, h2⟩ := key.2 (ori2 hn)
    obtain ⟨w, h3, h4⟩ := h h1
    exact h2 (OnePoint.coe_injective h4 ▸ h3)
  · intro h
    obtain ⟨z, h1, h2⟩ := key.1 (ori1 h)
    rcases hdic with h3 | h3
    · exact h3.trans (image_mono interior_subset)
    · obtain ⟨w, h4, h5⟩ := h3 h1
      exact absurd h2 (OnePoint.coe_injective h5 ▸ h4)

end Arr

end IGBlueprint.Lib.N53_1Fin
