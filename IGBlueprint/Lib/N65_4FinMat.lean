import IGBlueprint.Lib.N65_4FinEnd
import IGBlueprint.Lib.N65_3FinJoi
import IGBlueprint.Lib.N67_1FinClk
import IGBlueprint.Lib.N59_1FinTop

/-!
# Node 65.4: a piece of the bank is a piece of a walk

`cover_trk`: when the image of a piece of a simple curve `J` in the cover is a piece of a simple curve `W`, the two clocks are related by a strictly increasing change of
time. `meet_trans`, `ahead_trans`: common pieces of `W` and a third curve are then common pieces of the image of `J`. `bank_split`: a time of the bank with a
real image is a time of the new part before the foot, or of the old bank behind the joint.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric
open scoped Real

namespace IGBlueprint.Lib.N65_4Fin

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N64_5Fin (Trk)
open IGBlueprint.Lib.N59_1Fin (Param part_param Meet Ahead arc_simple arc_cut)
open IGBlueprint.Lib.N67_1Fin (Pic exists_pic)
open IGBlueprint.Lib.N65_3Fin (rest rest_ends spotOf col new_trk before_mem root_arm fits interiorStep orient_orient)

variable {u : ℂ} {J W A : Curve} {F : SphereMap} {x y p q T v : ℝ} {χ φ : ℝ → ℝ}

theorem trk_map_part {c D : Curve} {a b a' b' : ℝ} (h : Trk F c a b D a' b' χ) (hc : ContinuousOn F c.trace) (hx : x ∈ Icc a b) (hy : y ∈ Icc a b)
    (hxy : x ≤ y) : (c.part x y).map F = D.part (χ x) (χ y) := by
  have hs : Icc x y ⊆ Icc a b := Icc_subset_Icc hx.1 hy.2
  rw [N60_4Fin.part_map (h.inI hx).1 hxy (h.inI hy).2 hc]
  exact (N47_2Fin.part_of (d := D) (G := fun t => F (c.run t)) hxy (h.cont.mono hs) (h.mono.monotoneOn.mono hs) fun t ht => h.run t (hs ht)).symm

theorem const_run (a : Sph) : (Curve.const a).run 0 = a := by
  have h1 : (Curve.const a).run 0 ∈ (Curve.const a).trace := ⟨0, N47_2Fin.mem0, rfl⟩
  rw [DefectA06.trace_const] at h1; exact h1

/-- **The clock of an image in the cover.** -/
theorem cover_pic (hu : u ∈ H) (hJ : J.Simple) (h0 : ∀ r ∈ Ioc (0 : ℝ) 1, J.run r ≠ pt 0) (hc : ContinuousOn (coverOut u) J.trace) :
    ∃ φ, Pic (coverOut u) J φ ∧ StrictMonoOn φ (Icc 0 1) := by
  have hne : coverOut u (J.run (1/2)) ≠ coverOut u (J.run 1) ∨ ∃ r ∈ Icc (1/2 : ℝ) 1, coverOut u (J.run r) ≠ coverOut u (J.run (1/2)) := by
    by_contra hn
    push Not at hn
    have h1 := N59_2Fin.strict_clock hu (D := J) (E := Curve.const (coverOut u (J.run (1/2)))) (κ := fun _ => 0) (c := 1/2) (by norm_num)
      (fun _ _ _ _ _ => le_rfl) (fun r hr => by rw [hn.2 r hr]; exact const_run _) hJ (fun r hr => h0 r ⟨by linarith [hr.1], hr.2⟩)
    exact lt_irrefl _ (h1 ⟨le_rfl, by norm_num⟩ ⟨by norm_num, le_rfl⟩ (by norm_num))
  obtain ⟨φ, hφ⟩ : ∃ φ, Pic (coverOut u) J φ := by
    rcases hne with h | ⟨r, hr, h⟩
    · exact exists_pic hc ⟨by norm_num, by norm_num⟩ ⟨zero_le_one, le_rfl⟩ h
    · exact exists_pic hc ⟨by linarith [hr.1], hr.2⟩ ⟨by norm_num, by norm_num⟩ h
  exact ⟨φ, hφ, hφ.strict hu hJ h0⟩

theorem trk_of_param {φ : ℝ → ℝ} (h : Param A W.run φ p q) (hp : 0 ≤ p) (hpq : p < q) (hq : q ≤ 1) : Trk id W 0 1 A p q φ :=
  ⟨zero_lt_one, N47_2Fin.mem0, N47_2Fin.mem1, ⟨hp, hpq.le.trans hq⟩, ⟨hp.trans hpq.le, hq⟩, h.cont, h.mono, h.zero, h.one, h.run⟩

/-- **The change of time between a piece of the bank and a piece of a walk.** -/
theorem cover_trk (hu : u ∈ H) (hJ : J.Simple) (h0 : ∀ r ∈ Ioc (0 : ℝ) 1, J.run r ≠ pt 0) (hc : ContinuousOn (coverOut u) J.trace) (hW : W.Simple)
    (hx : 0 ≤ x) (hxy : x < y) (hy : y ≤ 1) (hp : 0 ≤ p) (hpq : p ≤ q) (hq : q ≤ 1) (e : (J.part x y).map (coverOut u) = W.part p q) :
    ∃ χ, Trk (coverOut u) J x y W p q χ := by
  set J₁ := J.part x y with hJ₁
  have hs := arc_simple hJ hx hxy hy
  obtain ⟨τ, hτ⟩ := part_param hJ hx hxy hy
  have hτ' := trk_of_param hτ hx hxy hy
  have hsub : J₁.trace ⊆ J.trace := N67_1Fin.part_sub hx hxy.le hy
  obtain ⟨φ, hφ, hφs⟩ := cover_pic hu hs (fun r hr => by
    have hrI : r ∈ Icc (0 : ℝ) 1 := ⟨hr.1.le, hr.2⟩
    rw [← hτ.run r hrI]
    have h1 := hτ.mono ⟨le_rfl, zero_le_one⟩ hrI hr.1
    rw [hτ.zero] at h1
    exact h0 _ ⟨hx.trans_lt h1, (hτ'.maps hrI).2.trans hy⟩) (hc.mono hsub)
  have hpq' : p < q := by
    refine lt_of_le_of_ne hpq fun h => ?_
    have h1 : ∀ s ∈ Icc (0 : ℝ) 1, (J₁.map (coverOut u)).run s = W.run p := fun s hs => by
      have h2 : (J₁.map (coverOut u)).run s ∈ (W.part p q).trace := by rw [← e]; exact ⟨s, hs, rfl⟩
      rw [← h, N15_1.trace_part W hp le_rfl (hpq.trans hq), Icc_self, image_singleton] at h2
      exact h2
    have h3 := N59_2Fin.strict_clock hu (D := J₁) (E := Curve.const (W.run p)) (κ := fun _ => 0) (c := 1/2) (by norm_num)
      (fun _ _ _ _ _ => le_rfl) (fun r hr => by
        have hrI : r ∈ Icc (0 : ℝ) 1 := ⟨by linarith [hr.1], hr.2⟩
        rw [← hφ.run r hrI, h1 _ (hφ.mem hrI)]; exact const_run _) hs (fun r hr => by
        have hrI : r ∈ Icc (0 : ℝ) 1 := ⟨by linarith [hr.1], hr.2⟩
        rw [← hτ.run r hrI]
        have h1 := hτ.mono ⟨le_rfl, zero_le_one⟩ hrI (by linarith [hr.1])
        rw [hτ.zero] at h1
        exact h0 _ ⟨hx.trans_lt h1, (hτ'.maps hrI).2.trans hy⟩)
    exact lt_irrefl _ (h3 ⟨le_rfl, by norm_num⟩ ⟨by norm_num, le_rfl⟩ (by norm_num))
  obtain ⟨ψ, hψ⟩ := part_param hW hp hpq' hq
  rw [← e] at hψ
  have h2 : Trk (coverOut u) J₁ 0 1 (J₁.map (coverOut u)) 0 1 φ :=
    ⟨zero_lt_one, N47_2Fin.mem0, N47_2Fin.mem1, N47_2Fin.mem0, N47_2Fin.mem1, hφ.cts, hφs, hφ.zero, hφ.one, hφ.run⟩
  obtain ⟨τ₁, h1⟩ := hτ'.inv
  exact ⟨_, (h1.comp h2).comp (trk_of_param hψ hp hpq' hq)⟩

/-- Common incoming pieces go over. -/
theorem meet_trans (hφ : Pic F J φ) (hs : StrictMonoOn φ (Icc 0 1)) (h : Trk F J x y W p q χ) (hW : W.Simple) (hA : A.Simple) (hT : T ∈ Ioo x y)
    (hv : v ≤ 1) (hm : Meet W A (χ T) v) : Meet (J.map F) A (φ T) v := by
  have hTI : T ∈ Icc x y := Ioo_subset_Icc_self hT
  obtain ⟨a, ha, b, hb, e⟩ := hm
  obtain ⟨c, hc, -, h2, -⟩ := arc_cut hA hW hb.1 hb.2 hv ha.1 ha.2 (h.mem hTI).2 e.symm (c := max a p) ⟨le_max_left _ _, max_lt ha.2 (h.mapsO hT).1⟩
  obtain ⟨x₁, hx₁, h3⟩ := h.surj (r := max a p) ⟨le_max_right _ _, (max_lt ha.2 (h.mapsO hT).1).le.trans (h.maps hTI).2⟩
  have h4 : x₁ < T := (h.lt_iff hx₁ hTI).1 (by rw [h3]; exact max_lt ha.2 (h.mapsO hT).1)
  refine ⟨φ x₁, ⟨(hφ.mem (h.inI hx₁)).1, hs (h.inI hx₁) (h.inI hTI) h4⟩, c, ⟨hb.1.trans hc.1, hc.2⟩, ?_⟩
  rw [hφ.part _ _ (h.inI hx₁).1 h4.le (h.inI hTI).2, trk_map_part h hφ.cont hx₁ hTI h4.le, h3, h2]

/-- Common outgoing pieces go over. -/
theorem ahead_trans (hφ : Pic F J φ) (hs : StrictMonoOn φ (Icc 0 1)) (h : Trk F J x y W p q χ) (hW : W.Simple) (hA : A.Simple) (hT : T ∈ Ioo x y)
    (hv : 0 ≤ v) (hm : Ahead W A (χ T) v) : Ahead (J.map F) A (φ T) v := by
  have hTI : T ∈ Icc x y := Ioo_subset_Icc_self hT
  obtain ⟨a, ha, b, hb, e⟩ := hm
  have h0 : χ T < min a q := lt_min ha.1 (h.mapsO hT).2
  obtain ⟨c, hc, h2⟩ : ∃ c ∈ Ioc v 1, A.part v c = W.part (χ T) (min a q) := by
    rcases (min_le_left a q).lt_or_eq with h1 | h1
    · obtain ⟨c, hc, -, -, h2⟩ := arc_cut hA hW hv hb.1 hb.2 (h.mem hTI).1 ha.1 ha.2 e.symm (c := min a q) ⟨h0.le, h1⟩
      obtain ⟨h3, h4⟩ := h2 h0
      exact ⟨c, ⟨h3, hc.2.le.trans hb.2⟩, h4⟩
    · exact ⟨b, hb, by rw [h1, e]⟩
  obtain ⟨y₁, hy₁, h3⟩ := h.surj (r := min a q) ⟨(h.maps hTI).1.trans h0.le, min_le_right _ _⟩
  have h4 : T < y₁ := (h.lt_iff hTI hy₁).1 (by rw [h3]; exact h0)
  refine ⟨φ y₁, ⟨hs (h.inI hTI) (h.inI hy₁) h4, (hφ.mem (h.inI hy₁)).2⟩, c, hc, ?_⟩
  rw [hφ.part _ _ (h.inI hTI).1 h4.le (h.inI hy₁).2, trk_map_part h hφ.cont hTI hy₁ h4.le, h3, h2]

/-! ### The two parts of the bank -/

variable {d : Fusion}

theorem bank_ne (hu : d.u ∈ H) (h : glue d) (hR : Rooted d) (s : Side) : ∀ r ∈ Ioc (0 : ℝ) 1, (joined d s).run r ≠ pt 0 := fun _ hr e =>
  hr.1.ne' ((joined_bank hu h hR s).1 ⟨hr.1.le, hr.2⟩ N47_2Fin.mem0 (e.trans (joined_bank hu h hR s).2.1.symm))

/-- **The times of the bank with an image off the half-plane.** -/
theorem bank_split (hu : d.u ∈ H) (h : glue d) (hR : Rooted d) (hin : (Fusion.past d).finish ∈ half) (s : Side) : let e := (Fusion.side d).orient s
    ∃ p ∈ Ioo (0 : ℝ) 1, ∃ χ ψ, Trk (upp d) (rootedArm d e) 0 (beforeFoot d e) (joined d s) 0 p χ ∧ Trk id (rest d e) 0 1 (joined d s) p 1 ψ ∧
      ∀ T ∈ Ioo (0 : ℝ) 1, coverOut d.u ((joined d s).run T) ∉ half →
        (∃ t ∈ Ioo 0 (beforeFoot d e), χ t = T) ∨ ∃ t ∈ Ioo (0 : ℝ) 1, ψ t = T := by
  intro e
  have hf := fits hu h hR e
  have ne : ∀ {c : Curve}, c.Simple → c.start ≠ c.finish := fun hc e' => zero_ne_one (hc N47_2Fin.mem0 N47_2Fin.mem1 e')
  obtain ⟨p, hp, χ₂, ψ, k1, k2⟩ := Trk.of_join (hf.fin.trans hf.start.symm) (ne hf.new) (ne hf.simple) (joined_bank hu h hR s).1
  obtain ⟨χ₁, k0, -⟩ := new_trk h hR e
  refine ⟨p, hp, _, ψ, k0.comp k1, k2, fun T hT hn => ?_⟩
  rcases lt_trichotomy T p with h1 | h1 | h1
  · exact Or.inl ((k0.comp k1).surjO ⟨hT.1, h1⟩)
  · refine absurd ?_ hn
    have h2 : (joined d s).run p = spotOf d e := k1.runR.trans hf.fin
    rw [h1, h2]
    exact interiorStep d hu h hin e
  · exact Or.inr (k2.surjO ⟨h1, hT.2⟩)

end IGBlueprint.Lib.N65_4Fin
