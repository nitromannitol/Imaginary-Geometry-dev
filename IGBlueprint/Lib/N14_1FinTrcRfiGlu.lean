import IGBlueprint.Lib.N14_1FinTrcInnCut
import IGBlueprint.Lib.N14_1FinOvlPar

/-!
# Completions of a record, part 1: a record with two new exterior pieces

`comp n E r`: the record `r` with the exterior piece `E .bottom` before it and `E .top` after it, both given in the pictures of
their windows. `Glue`: the data; `Glue.path` is a path of the completed curve in the times of the old curve `x`.
* `Glue.eq`, `Glue.inj`, `Glue.cross`: it is a path of the completed curve, injective, and passes both boxes at the old times.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology

namespace IGBlueprint.Lib.N14_1FinTrc
open IGBlueprint IGBlueprint.Lib.N14_1FinTst IGBlueprint.Lib.N11_3Fin
open IGBlueprint.Lib.N14_1FinTrcInn (Cross pic tm oth pic_cont map_seg cen_eq unc_cen)
open IGBlueprint.Lib.N10_9Fin (dl)

attribute [-instance] curveTopology

local notation "I" => unitInterval

/-! ### Points of a picture -/

/-- The point in the picture. -/
def toP (n : ℕ) (e : End) (p : Sph) : Sph := match e with
  | .bottom => dl (lev n .bottom) p
  | .top => antiExchange (dl (lev n .top) p)

/-- Back from the picture. -/
def ofP (n : ℕ) (e : End) (p : Sph) : Sph := match e with
  | .bottom => dl (-lev n .bottom) p
  | .top => dl (-lev n .top) (antiExchange p)

theorem dl_ct (h : ℝ) : Continuous (dl h) := N10_9Fin.dil_cont h

theorem dl_neg' (h : ℝ) (p : Sph) : dl h (dl (-h) p) = p := by
  have := N10_9Fin.dl_neg (-h) p; rwa [neg_neg] at this

theorem ofP_toP (n : ℕ) (e : End) (p : Sph) : ofP n e (toP n e p) = p := by
  cases e
  · exact N10_9Fin.dl_neg _ _
  · show dl _ (antiExchange (antiExchange _)) = p
    rw [anti_anti]; exact N10_9Fin.dl_neg _ _

theorem toP_ofP (n : ℕ) (e : End) (p : Sph) : toP n e (ofP n e p) = p := by
  cases e
  · exact dl_neg' _ _
  · show antiExchange (dl _ (dl _ (antiExchange p))) = p
    rw [dl_neg', anti_anti]

theorem toP_cont (n : ℕ) (e : End) : Continuous (toP n e) := by
  cases e
  · exact dl_ct _
  · exact continuous_anti.comp (dl_ct _)

theorem ofP_cont (n : ℕ) (e : End) : Continuous (ofP n e) := by
  cases e
  · exact dl_ct _
  · exact (dl_ct _).comp continuous_anti

theorem toP_log (n : ℕ) (ζ : ℂ) : toP n .bottom (logPoint ζ) = logPoint (ζ + n) ∧
    toP n .top (logPoint ζ) = logPoint (n - (starRingEnd ℂ) ζ) := by
  constructor
  · show dl _ _ = _
    rw [N10_9Fin.dl_log]; congr 1; simp [lev, End.sign]
  · show antiExchange (dl _ _) = _
    rw [N10_9Fin.dl_log, anti_log]; congr 1; simp [lev, End.sign]

theorem toP_ends (n : ℕ) : toP n .bottom (pt 0) = pt 0 ∧ toP n .bottom pole = pole ∧ toP n .top (pt 0) = pole ∧
    toP n .top pole = pt 0 := by
  refine ⟨N10_9Fin.dl_zero _, N10_9Fin.dl_pole _, ?_, ?_⟩
  · show antiExchange (dl _ _) = _
    rw [N10_9Fin.dl_zero, N3_2.anti_zero]
  · show antiExchange (dl _ _) = _
    rw [N10_9Fin.dl_pole, N3_2.anti_pole]

theorem ofP_log (n : ℕ) (e : End) (ζ : ℂ) : ofP n e (logPoint ζ) = logPoint (back n e ζ) := by
  have h : toP n e (logPoint (back n e ζ)) = logPoint ζ := by
    cases e
    · rw [(toP_log n _).1]; congr 1; simp [back]
    · rw [(toP_log n _).2]; congr 1; simp [back]
  rw [← h, ofP_toP]

theorem point_cases (p : Sph) : p = pt 0 ∨ p = pole ∨ ∃ ζ : ℂ, p = logPoint ζ := by
  by_cases h1 : p = pole
  · exact Or.inr (Or.inl h1)
  by_cases h0 : p = pt 0
  · exact Or.inl h0
  · refine Or.inr (Or.inr ⟨Complex.log (value p), ?_⟩)
    have h2 := N17_2Chart.pt_value h1
    have h3 : value p ≠ 0 := fun h => h0 (by rw [← h2, h])
    unfold logPoint
    rw [Complex.exp_log h3, h2]

theorem low_high {h h' : ℝ} (hh : h ≤ h') {p : Sph} (h1 : low h p) (h2 : high h' p) : False := by
  rcases point_cases p with rfl | rfl | ⟨ζ, rfl⟩
  · exact N14_1FinOvl.not_high_zero _ h2
  · exact N14_1FinOvl.not_low_pole _ h1
  · rw [N14_1FinOvl.low_log] at h1
    rw [N14_1FinOvl.high_log] at h2
    linarith

/-- **The other window**: low points of one picture are high in the other one. -/
theorem flip_high {n : ℕ} {e : End} {h : ℝ} {p : Sph} (hp : low h p) : high (2 * n - h) (toP n (oth e) (ofP n e p)) := by
  rcases point_cases p with rfl | rfl | ⟨ζ, rfl⟩
  · refine Or.inl ?_
    have h0 := toP_ends n
    cases e
    · have : ofP n .bottom (pt 0) = pt 0 := by conv_lhs => rw [← h0.1, ofP_toP]
      rw [this]; exact h0.2.2.1
    · have : ofP n .top (pt 0) = pole := by conv_lhs => rw [← h0.2.2.2, ofP_toP]
      rw [this]; exact h0.2.1
  · exact absurd hp (N14_1FinOvl.not_low_pole _)
  · rw [N14_1FinOvl.low_log] at hp
    rw [ofP_log]
    cases e
    · show high _ (toP n .top _)
      rw [(toP_log n _).2, N14_1FinOvl.high_log]; simp [back]; linarith
    · show high _ (toP n .bottom _)
      rw [(toP_log n _).1, N14_1FinOvl.high_log]; simp [back]; linarith

theorem oth_oth (e : End) : oth (oth e) = e := by cases e <;> rfl

theorem tm_oth (e : End) (s : ℝ) : tm (oth e) (1 - s) = tm e s := by cases e <;> simp [tm, oth]

theorem tm_mem (e : End) {s : ℝ} (hs : s ∈ I) : tm e s ∈ I := by
  cases e
  · exact hs
  · exact ⟨by simp only [tm]; linarith [hs.2], by simp only [tm]; linarith [hs.1]⟩

/-! ### The picture of a path -/

/-- The path of the picture. -/
def picF (n : ℕ) (e : End) (F : ℝ → Sph) (s : ℝ) : Sph := toP n e (F (tm e s))

theorem pic_eq (n : ℕ) (e : End) (x : Curve) : pic n e x = picF n e x.run := by cases e <;> rfl

theorem picF_cont {n : ℕ} {e : End} {F : ℝ → Sph} (hF : Continuous F) : Continuous (picF n e F) := by
  refine (toP_cont n e).comp (hF.comp ?_)
  cases e
  · exact continuous_id
  · exact continuous_const.sub continuous_id

theorem picF_oth (n : ℕ) (e : End) (F : ℝ → Sph) (s : ℝ) :
    picF n (oth e) F (1 - s) = toP n (oth e) (ofP n e (picF n e F s)) := by
  unfold picF; rw [ofP_toP, tm_oth]

variable {n : ℕ} {F : ℝ → Sph} {a b : ℝ}

theorem cen_seg_b (hF : Continuous F) (ha : a ∈ I) (hb : b ∈ I) :
    cen n .bottom (seg F a b) = seg (picF n .bottom F) a b := map_seg (dl_ct _) hF.continuousOn ha hb

theorem cen_seg_t (hF : Continuous F) (ha : a ∈ I) (hb : b ∈ I) :
    cen n .top (seg F a b) = seg (picF n .top F) (1 - b) (1 - a) := by
  show (((seg F a b).map (dl (lev n .top))).map antiExchange).rev = _
  have h1 : Continuous (dl (lev n .top) ∘ F) := (dl_ct _).comp hF
  rw [map_seg (dl_ct _) hF.continuousOn ha hb, map_seg continuous_anti h1.continuousOn ha hb,
    seg_rev (continuous_anti.comp h1).continuousOn ha hb]
  refine N17_2Chart.ofFun_congr fun u => ?_
  show antiExchange (dl _ (F (b + (a - b) * u))) = antiExchange (dl _ (F (1 - (1 - b + (1 - a - (1 - b)) * u))))
  congr 3; ring

theorem cen_seg (hF : Continuous F) (e : End) : cen n e (seg F 0 1) = seg (picF n e F) 0 1 := by
  cases e
  · exact cen_seg_b hF I0 I1
  · rw [cen_seg_t hF I0 I1, sub_self, sub_zero]

/-- **The central record of a path.** -/
theorem reading_path {G : End → EndBox} (hG : ∀ e, (G e).valid) (hF : Continuous F) {S T : End → ℝ}
    (h : ∀ e, Cross (G e) (picF n e F) (S e) (T e)) (h1 : S .bottom + T .top ≤ 1) :
    reading n G (seg F 0 1) = seg F (S .bottom) (1 - S .top) := by
  have b0 := (h .bottom).S0
  have b1 := (h .bottom).ST
  have b2 := (h .bottom).T1
  have t0 := (h .top).S0
  have t1 := (h .top).ST
  have t2 := (h .top).T1
  have ib : S .bottom ∈ I := ⟨b0, b1.trans b2⟩
  have it : 1 - S .top ∈ I := ⟨by linarith, by linarith⟩
  have e1 : cut n (G .bottom) .bottom (seg F 0 1) = seg F (S .bottom) 1 := by
    unfold cut
    rw [cen_seg hF, ((h .bottom).pieces (hG _) (picF_cont hF).continuousOn le_rfl b0 b2 le_rfl).2.2.2.2,
      ← cen_seg_b hF ib I1, unc_cen]
  unfold reading
  rw [e1]
  unfold cut
  rw [cen_seg_t hF ib I1, sub_self, ((h .top).pieces (hG _) (picF_cont hF).continuousOn le_rfl t0 (by linarith)
    (by linarith)).2.2.2.2]
  have := cen_seg_t (n := n) hF ib it
  rw [sub_sub_cancel] at this
  rw [← this, unc_cen]

theorem unc_seg_b {g : ℝ → Sph} (hg : Continuous g) (ha : a ∈ I) (hb : b ∈ I) :
    unc n .bottom (seg g a b) = seg (ofP n .bottom ∘ g) a b := map_seg (dl_ct _) hg.continuousOn ha hb

theorem unc_seg_t {g : ℝ → Sph} (hg : Continuous g) (ha : a ∈ I) (hb : b ∈ I) :
    unc n .top (seg g a b) = seg (ofP n .top ∘ g) b a := by
  show (((seg g a b).map antiExchange).rev).map (dl (-lev n .top)) = _
  have h1 : Continuous (antiExchange ∘ g) := continuous_anti.comp hg
  rw [map_seg continuous_anti hg.continuousOn ha hb, seg_rev h1.continuousOn ha hb,
    map_seg (dl_ct _) h1.continuousOn hb ha]
  rfl

/-- The record with two exterior pieces, which are given in the pictures of the windows. -/
def comp (n : ℕ) (E : End → Curve) (r : Curve) : Curve := (unc n .bottom (E .bottom)).join (r.join (unc n .top (E .top)))

end IGBlueprint.Lib.N14_1FinTrc
