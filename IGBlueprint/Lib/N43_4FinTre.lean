import IGBlueprint.Lib.N43_4FinShr
import IGBlueprint.Lib.N43_4FinAsm

/-!
# Node 43.4 without relays: the open statements and the assembly

The relays of `N43_4FinDefs` are not needed. Two arms of one colour which share a point and then part enclose a region. The full arm of
the other colour from a seed of the region would have to leave it, and it does not meet the two arms.

* `MissArm`: a ray which ends at a contact of a full arm, where the arm is not at the end of an excursion, has met the arm;
* `SideStep`: before such a contact the arm comes along the shore from the side `behind`;
* `PointStep`: a full arm misses a given real point.

`of_miss`: 43.4 from these and from the steps on rays (`RayStep`, `PolarStep`, `SameStep`, `OppStep`, `PairStep`), `HelpStep` and
`ShapeStep`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N43_4Fin

open IGBlueprint
open IGBlueprint.Lib.N43_3Fin (dual_flowing steps_valid field_unsigned)

local notation "𝕀" => unitInterval

/-- **A ray which ends at a contact of a full arm** that is not the end of an excursion of the arm has met the arm. -/
def MissArm : Prop :=
  ∀ (K : ℝ) (w : Word) (s c : Side) (v z : ℂ), 8 ≤ K → w.twoEnded K → v ∈ H → z ∈ H → v ≠ z →
    ∀ᵐ h ∂(w.unsigned K).law, ∀ x ∈ s.opp.ray, (ray K w c v h).finish = realPt x →
      ∀ t ∈ 𝕀, (full K w s z h).run t = realPt x → ¬ Lands (full K w s z h) t →
        ((ray K w c v h).trace ∩ (full K w s z h).trace ∩ half).Nonempty

/-- **The side of the earlier contacts.** -/
def SideStep : Prop :=
  ∀ (K : ℝ) (w : Word) (s : Side) (z : ℂ), 8 ≤ K → w.twoEnded K → z ∈ H →
    ∀ᵐ h ∂(w.unsigned K).law, ∀ t ∈ Ioo (0 : ℝ) 1, ∀ x ∈ s.opp.ray, (full K w s z h).run t = realPt x → ¬ Lands (full K w s z h) t →
      ∃ r ∈ Ico 0 t, ∀ r' ∈ Ioo r t, ∀ y : ℝ, (full K w s z h).run r' = realPt y → y ∈ behind w s x

/-- **A full arm misses a given real point.** -/
def PointStep : Prop :=
  ∀ (K : ℝ) (w : Word) (s : Side) (z : ℂ) (q : ℝ), 8 ≤ K → w.twoEnded K → z ∈ H →
    ∀ᵐ h ∂(w.unsigned K).law, realPt q ∉ (full K w s z h).trace

/-- The direction of the side `behind`. -/
def dir (w : Word) (s : Side) (x : ℝ) : ℝ := if w.cum s.opp |x| < 0 then -s.opp.sign else s.opp.sign

theorem dir_cases (w : Word) (s : Side) (x : ℝ) : dir w s x = 1 ∨ dir w s x = -1 := by
  unfold dir; split_ifs <;> cases s <;> simp [Side.opp, Side.sign]

theorem abs_ray {c : Side} {x : ℝ} (h : x ∈ c.ray) : |x| = c.sign * x := by
  have h' : 0 < c.sign * x := h
  cases c <;> simp only [Side.sign] at h' ⊢
  · rw [abs_of_neg (by linarith)]; ring
  · rw [abs_of_pos (by linarith)]; ring

theorem behind_dir {w : Word} {s : Side} {x y : ℝ} (hx : x ∈ s.opp.ray) (hy : y ∈ s.opp.ray) (h : y ∈ behind w s x) :
    dir w s x * y < dir w s x * x := by
  unfold behind at h
  unfold dir
  split_ifs at h ⊢ with hc
  · have h' : |x| < |y| := h
    rw [abs_ray hx, abs_ray hy] at h'; linarith
  · have h' : |y| < |x| := h
    rwa [abs_ray hx, abs_ray hy] at h'

variable {K : ℝ} {w : Word}

theorem side_countable : Countable Side := by
  refine ⟨fun s => Side.casesOn s 0 1, ?_⟩
  intro a b h
  cases a <;> cases b <;> first | rfl | exact absurd h (by simp)

attribute [local instance] side_countable

/-- What is used of one arm. -/
theorem ae_arm (hSh : ShapeStep) (hH : HelpStep) (hZ : PolarStep) (hK : 8 ≤ K) (hw : w.twoEnded K) {d : ℕ → ℂ}
    (hd : denseList hWin d) {z : ℂ} (hz : z ∈ H) : ∀ᵐ h ∂(w.unsigned K).law, ∀ s : Side, Arm s (full K w s z h) ∧
      (full K w s z h).start = pt z ∧ Helped (full K w s z h) d (fun i => ray K w s (d i) h) ∧
      ∀ i, pt (d i) ≠ (full K w s z h).start → ∀ c : Side, (full K w s z h).start ∉ (ray K w c (d i) h).trace := by
  have hk := dual_flowing hK
  have hdH : ∀ i, d i ∈ H := fun i => hd.1 ⟨i, rfl⟩
  have hp : ∀ᵐ h ∂(w.unsigned K).law, ∀ i, ∀ c : Side, d i ≠ z → pt z ∉ (ray K w c (d i) h).trace := by
    refine ae_all_iff.2 fun i => ae_all_iff.2 fun c => ?_
    by_cases hi : d i = z
    · exact ae_of_all _ fun _ h => absurd hi h
    · filter_upwards [hZ (dual K) c.θ (w.unsigned K) (d i) z hk.1.1 hk.2 (steps_valid K w) (hdH i) hz hi] with h h1 _ using h1
  filter_upwards [hp, ae_all_iff.2 fun s => hSh K w s z hK hw hz, ae_all_iff.2 fun s => hH K w s z d hK hw hz hd] with h h1 h2 h3 s
  obtain ⟨m1, m2, m3, m4⟩ := h2 s
  refine ⟨⟨m1, by rw [m2]; exact ⟨z, hz, rfl⟩, m3, m4⟩, m2, h3 s, fun i hi c => ?_⟩
  rw [m2] at hi ⊢
  exact h1 i c fun e => hi (by rw [e])

/-- What is used of the rays. -/
theorem ae_rays2 (hR : RayStep) (hS : SameStep) (hO : OppStep) (hP : PairStep) (hK : 8 ≤ K) (hw : w.twoEnded K) {d : ℕ → ℂ}
    (hd : denseList hWin d) : ∀ᵐ h ∂(w.unsigned K).law, ∀ s : Side, Fam d (fun i => ray K w s (d i) h) ∧
      (∀ i j, d i ≠ d j → ∀ m ∈ half, m ∈ (ray K w s (d i) h).trace → m ∉ (ray K w s.opp (d j) h).trace) ∧
      ∀ c : Side, ∀ i j, d i ≠ d j → ∀ x ∈ s.opp.ray, (ray K w s (d i) h).finish = realPt x → (ray K w c (d j) h).finish = realPt x →
        ((ray K w s (d i) h).trace ∩ (ray K w c (d j) h).trace ∩ half).Nonempty := by
  have hk := dual_flowing hK
  have hdH : ∀ i, d i ∈ H := fun i => hd.1 ⟨i, rfl⟩
  have hb := steps_valid K w
  refine ae_all_iff.2 fun s => ?_
  have h1 := ae_all_iff.2 fun i => hR (dual K) s.θ (w.unsigned K) (d i) hk.1.1 hk.2 hb (hdH i)
  have h2 : ∀ᵐ h ∂(w.unsigned K).law, ∀ i j, d i ≠ d j → ∀ p ∈ 𝕀, ∀ q ∈ 𝕀,
      (ray K w s (d i) h).run p = (ray K w s (d j) h).run q → (ray K w s (d i) h).run p ∈ half →
        Joins (ray K w s (d i) h) p (ray K w s (d j) h) q := by
    refine ae_all_iff.2 fun i => ae_all_iff.2 fun j => ?_
    by_cases hij : d i = d j
    · exact ae_of_all _ fun _ h => absurd hij h
    · filter_upwards [hS (dual K) s.θ (w.unsigned K) (d i) (d j) hk.1.1 hk.2 hb (hdH i) (hdH j) hij] with h h3 _
      exact h3
  have h3 : ∀ᵐ h ∂(w.unsigned K).law, ∀ c : Side, ∀ i j, d i ≠ d j → ∀ x ∈ s.opp.ray, (ray K w s (d i) h).finish = realPt x →
      (ray K w c (d j) h).finish = realPt x → ((ray K w s (d i) h).trace ∩ (ray K w c (d j) h).trace ∩ half).Nonempty := by
    refine ae_all_iff.2 fun c => ae_all_iff.2 fun i => ae_all_iff.2 fun j => ?_
    by_cases hij : d i = d j
    · exact ae_of_all _ fun _ h => absurd hij h
    · filter_upwards [hP K w s c (d i) (d j) hK hw (hdH i) (hdH j) hij] with h h1 _ using h1
  filter_upwards [h1, h2, h3, ae_opp hO hK hdH s] with h a1 a2 a3 a4 using ⟨⟨fun i => (a1 i).1, a2⟩, a4, a3⟩

/-- What is used of an arm and the rays. -/
theorem ae_miss2 (hM : MissArm) (hK : 8 ≤ K) (hw : w.twoEnded K) {d : ℕ → ℂ} (hd : denseList hWin d) {z : ℂ} (hz : z ∈ H) :
    ∀ᵐ h ∂(w.unsigned K).law, ∀ s c : Side, ∀ j, d j ≠ z → ∀ x ∈ s.opp.ray, (ray K w c (d j) h).finish = realPt x →
      ∀ t ∈ 𝕀, (full K w s z h).run t = realPt x → ¬ Lands (full K w s z h) t →
        ((ray K w c (d j) h).trace ∩ (full K w s z h).trace ∩ half).Nonempty := by
  refine ae_all_iff.2 fun s => ae_all_iff.2 fun c => ae_all_iff.2 fun j => ?_
  by_cases hj : d j = z
  · exact ae_of_all _ fun _ h => absurd hj h
  · filter_upwards [hM K w s c (d j) z hK hw (hd.1 ⟨j, rfl⟩) hz hj] with h h1 _ using h1

/-- **Arms of different colours** have no common point but a common start. -/
theorem ae_apart (hR : RayStep) (hZ : PolarStep) (hS : SameStep) (hO : OppStep) (hH : HelpStep) (hP : PairStep) (hSh : ShapeStep)
    (hM : MissArm) (hK : 8 ≤ K) (hw : w.twoEnded K) {z u : ℂ} (hz : z ∈ H) (hu : u ∈ H) :
    ∀ᵐ h ∂(w.unsigned K).law, ∀ s : Side, ∀ t ∈ 𝕀, ∀ t' ∈ 𝕀, (full K w s.opp u h).run t' = (full K w s z h).run t → pt z = pt u ∧
      (full K w s z h).run t = pt z := by
  obtain ⟨d, hd⟩ : ∃ d : ℕ → ℂ, denseList hWin d := N43_1Fin.exists_dense hWin ⟨z, hz⟩
  filter_upwards [ae_arm hSh hH hZ hK hw hd hz, ae_arm hSh hH hZ hK hw hd hu, ae_rays2 hR hS hO hP hK hw hd, ae_miss2 hM hK hw hd hz,
    ae_miss2 hM hK hw hd hu] with h a1 a2 a3 a4 a5 s t ht t' ht' e
  obtain ⟨b1, b2, b3, b4⟩ := a1 s
  obtain ⟨c1, c2, c3, c4⟩ := a2 s.opp
  have hz0 : t = 0 ∧ t' = 0 := by
    refine meet_zero (R := fun i => ray K w s (d i) h) (R' := fun i => ray K w s.opp (d i) h) (a3 s).1.simple (a3 s.opp).1.simple b1 b3
      c1 c3 (fun i hi => b4 i hi _) (fun i hi => c4 i hi _) (a3 s).2.1 ((a3 s).2.2 s.opp) ?_
      (fun j hj => a4 s s.opp j fun e => hj (by rw [e, b2])) ?_ ht ht' e
    · have := (a3 s.opp).2.2 s; rwa [opp_opp] at this
    · intro j hj
      have := a5 s.opp s j fun e => hj (by rw [e, c2])
      rwa [opp_opp] at this
  obtain ⟨rfl, rfl⟩ := hz0
  exact ⟨b2.symm.trans (e.symm.trans c2), b2⟩

/-- **Node 43.4 without relays.** -/
theorem of_miss (hR : RayStep) (hZ : PolarStep) (hS : SameStep) (hO : OppStep) (hH : HelpStep) (hP : PairStep) (hSh : ShapeStep)
    (hM : MissArm) (hD : SideStep) (hQ : PointStep) : Statement := by
  intro K w z u hK hw hz hu
  obtain ⟨d, hd⟩ : ∃ d : ℕ → ℂ, denseList hWin d := N43_1Fin.exists_dense hWin ⟨z, hz⟩
  have hdH : ∀ i, d i ∈ H := fun i => hd.1 ⟨i, rfl⟩
  have hfree : ∀ {v : ℂ}, v ∈ H → ∀ᵐ h ∂(w.unsigned K).law, ∀ i, d i ≠ v → ∀ s : Side,
      Disjoint (full K w s v h).trace (full K w s.opp (d i) h).trace := fun {v} hv => by
    refine ae_all_iff.2 fun i => ?_
    by_cases hi : d i = v
    · exact ae_of_all _ fun _ h => absurd hi h
    · filter_upwards [ae_apart hR hZ hS hO hH hP hSh hM hK hw hv (hdH i)] with h h1 _ s
      refine disjoint_left.2 ?_
      rintro _ ⟨t, ht, rfl⟩ ⟨t', ht', e⟩
      exact hi (OnePoint.coe_injective (h1 s t ht t' ht' e).1).symm
  have hside : ∀ {v : ℂ}, v ∈ H → ∀ᵐ h ∂(w.unsigned K).law, ∀ s : Side, ∀ t ∈ Ioo (0 : ℝ) 1, ∀ x ∈ s.opp.ray,
      (full K w s v h).run t = realPt x → ¬ Lands (full K w s v h) t → Arm s (full K w s v h) →
        Side1 (dir w s x) (full K w s v h) t x := fun {v} hv => by
    filter_upwards [ae_all_iff.2 fun s => hD K w s v hK hw hv] with h h1 s t ht x hx e hl ha
    obtain ⟨r, hr, h2⟩ := h1 s t ht x hx e hl
    refine ⟨r, hr, fun r' hr' y hy => behind_dir hx ?_ (h2 r' hr' y hy)⟩
    have hI : r' ∈ 𝕀 := ⟨hr.1.trans hr'.1.le, (hr'.2.trans ht.2).le⟩
    rcases ha.mem hI (hy ▸ real_not_half y) with ⟨h3, -⟩ | ⟨-, y', hy', h3⟩
    · exact absurd h3 (hr'.2.trans ht.2).ne
    · have h4 : (y' : ℂ) = y := OnePoint.coe_injective (h3.trans hy)
      rw [← Complex.ofReal_injective h4]; exact hy'
  have key : ∀ᵐ h ∂(w.unsigned K).law, ∀ s : Side,
      let a := full K w s z h
      let b := full K w s u h
      let c := full K w s.opp u h
      a.trace ∩ c.trace = (if z = u then {pt z} else ∅) ∧ a.meetsLikeTree b s := by
    filter_upwards [ae_arm hSh hH hZ hK hw hd hz, ae_arm hSh hH hZ hK hw hd hu, ae_rays2 hR hS hO hP hK hw hd, ae_miss2 hM hK hw hd hz,
      ae_miss2 hM hK hw hd hu, ae_apart hR hZ hS hO hH hP hSh hM hK hw hz hu, hfree hz, hfree hu, hside hz, hside hu, ae_all_iff.2 fun s => ae_all_iff.2 fun q : ℚ =>
        hQ K w s z q hK hw hz, ae_all_iff.2 fun i => ae_arm hSh hH hZ hK hw hd (hdH i)]
      with h a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 s
    obtain ⟨ha, a0, haH, pa⟩ := a1 s
    obtain ⟨hb, b0, hbH, pb⟩ := a2 s
    obtain ⟨hc, c0, hcH, pc⟩ := a2 s.opp
    refine ⟨?_, ?_⟩
    · split_ifs with hzu
      · subst hzu
        refine Subset.antisymm ?_ ?_
        · rintro _ ⟨⟨t, ht, rfl⟩, t', ht', e⟩
          exact (a6 s t ht t' ht' e).2
        · rintro _ rfl
          exact ⟨⟨0, ⟨le_rfl, zero_le_one⟩, a0⟩, 0, ⟨le_rfl, zero_le_one⟩, c0⟩
      · refine eq_empty_of_forall_notMem ?_
        rintro _ ⟨⟨t, ht, rfl⟩, t', ht', e⟩
        exact hzu (OnePoint.coe_injective (a6 s t ht t' ht' e).1)
    · intro t ht t' ht' e
      by_cases hzu : z = u
      · subst hzu
        have e' : t = t' := ha.simple ht ht' e
        subst e'
        refine ⟨fun _ => rfl, fun h1 => ?_⟩
        have h0 : 0 < t := ha.pos ht (shore_not_half h1)
        exact ⟨0, ⟨le_rfl, h0⟩, 0, ⟨le_rfl, h0⟩, ha.start, rfl⟩
      · have hJ : ∀ t ∈ 𝕀, ∀ v ∈ 𝕀, (full K w s z h).run t = (full K w s u h).run v → Joins (full K w s z h) t (full K w s u h) v :=
          fun t ht v hv e => joins_of_free ha hb hd (C := fun i => full K w s.opp (d i) h) (fun i => ⟨(a12 i s.opp).1, (a12 i s.opp).2.1⟩)
            (fun i hi => a7 i (fun e => hi (by rw [e, a0])) s) (fun i hi => a8 i (fun e => hi (by rw [e, b0])) s) ht hv e
        refine ⟨fun hh => (hJ t ht t' ht' e).part ha.simple hb.simple ht ht', fun hx => ?_⟩
        have hx' : (full K w s u h).run t' ∈ s.opp.physicalRay := e ▸ hx
        obtain ⟨x, hxs, hxe⟩ := hx
        have hn := shore_not_half (s := s.opp) ⟨x, hxs, hxe⟩
        have hn' := shore_not_half hx'
        have i1 : t ∈ Ioo (0 : ℝ) 1 := ⟨ha.pos ht hn, ha.lt_one ht fun h2 => shore_disj h2 ⟨x, hxs, hxe⟩⟩
        have i2 : t' ∈ Ioo (0 : ℝ) 1 := ⟨hb.pos ht' hn', hb.lt_one ht' fun h2 => shore_disj h2 hx'⟩
        obtain ⟨r, hr, v, hv, h1, h2⟩ := before_shore (a3 s).1 ha hb haH hbH (fun i hi => pa i hi s) (fun i hi => pb i hi s)
          ((a3 s).2.2 s) (fun j hj => a4 s s j fun e => hj (by rw [e, a0])) (fun j hj => a5 s s j fun e => hj (by rw [e, b0]))
          (dir_cases w s x) (fun hl => a9 s t i1 x hxs hxe.symm hl ha) (fun hl => a10 s t' i2 x hxs (e.symm.trans hxe.symm) hl hb)
          (a11 s) hJ i1 i2 hxs hxe.symm (e.symm.trans hxe.symm)
        exact ⟨r, hr, v, hv, h1, h2.part ha.simple hb.simple ⟨hr.1, hr.2.le.trans ht.2⟩ ⟨hv.1, hv.2.le.trans ht'.2⟩⟩
  rw [← field_unsigned] at key
  exact ae_of_ae_map N7_1F.measurable_neg_fld.aemeasurable key

end IGBlueprint.Lib.N43_4Fin
