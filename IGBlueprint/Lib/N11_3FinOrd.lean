import IGBlueprint.Lib.N11_1RepBank
import IGBlueprint.Lib.N11_1RepNear
import IGBlueprint.Lib.N11_1FinCloseB
import IGBlueprint.Lib.N11_1FinCycB

/-! # Node 11.3: two partitions with the same gates order the accesses in the same way

`Pr` collects what a valid comparison says about its two partitions. The point zero is accessible through the common
region in both charts, so by `N11_1FinCyc.cyc` two other common accesses with equal sides are in the same order. -/

set_option autoImplicit false
noncomputable section

open Filter Topology Set Metric Function
open IGBlueprint.Lib.N11_1FinCov (box isOpen_box)
open IGBlueprint.Lib.N11_1FinRail
open IGBlueprint.Lib.N11_1FinGeo
open IGBlueprint.Lib.N11_1FinDefs
open IGBlueprint.Lib.N11_1FinCyc

namespace IGBlueprint.Lib.N11_3Fin

open IGBlueprint IGBlueprint.Lib.N11_1Rep IGBlueprint.Lib.N11_1RepNear

/-! ### Paths -/

theorem joined {O S : Set ℂ} (hO : IsOpen O) (hS : IsPreconnected S) (h : S ⊆ O) {a b : ℂ} (ha : a ∈ S) (hb : b ∈ S) :
    JoinedIn O a b := by
  have h1 : IsConnected (connectedComponentIn O a) := isConnected_connectedComponentIn_iff.2 (h ha)
  have h2 := (hO.connectedComponentIn.isConnected_iff_isPathConnected).1 h1
  exact (h2.joinedIn a (mem_connectedComponentIn (h ha)) b (hS.subset_connectedComponentIn ha h hb)).mono
    (connectedComponentIn_subset _ _)

/-- A path to a boundary point can begin at any joined point. -/
theorem acc_pre {O : Set ℂ} {N N' : ℂ → ℂ} {w w₁ : ℂ} {γ : ℝ → ℂ} {x y : ℝ} (h : JoinedIn O w w₁)
    (A : Acc O N N' w₁ γ x y) : ∃ γ', Acc O N N' w γ' x y := by
  obtain ⟨p, hp⟩ := h
  set g : ℝ → ℂ := fun t => if t ≤ 1 / 2 then p.extend (2 * t) else γ (2 * t - 1) with hg
  have e1 : ∀ t ∈ Icc (0 : ℝ) (1 / 2), g t = p.extend (2 * t) := fun t ht => by simp only [hg]; rw [ite_eq_left ht.2]
  have e2 : ∀ t : ℝ, 1 / 2 ≤ t → g t = γ (2 * t - 1) := fun t ht => by
    rcases eq_or_lt_of_le ht with rfl | h
    · simp only [hg]
      rw [ite_eq_left le_rfl, show (2 : ℝ) * (1 / 2) = 1 by norm_num, sub_self, A.base, p.extend_one]
    · simp only [hg]; rw [ite_eq_right (not_le.2 h)]
  have hm : Tendsto (fun t : ℝ => 2 * t - 1) (𝓝[<] 1) (𝓝[<] 1) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
    · have : ContinuousAt (fun t : ℝ => 2 * t - 1) 1 := by fun_prop
      have h := this.tendsto
      norm_num at h
      exact h.mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with t ht
      have : t < 1 := ht
      exact show 2 * t - 1 < 1 by linarith
  have hev : ∀ᶠ t : ℝ in 𝓝[<] 1, 1 / 2 ≤ t := nhdsWithin_le_nhds (Ici_mem_nhds (by norm_num))
  refine ⟨g, ⟨fun t ht => ?_, ?_, fun t ht => ?_, ?_, ?_⟩⟩
  · have h1 : ContinuousOn g (Icc 0 (1 / 2) ∪ Icc (1 / 2) ((t + 1) / 2)) := by
      refine ContinuousOn.union_of_isClosed ?_ ?_ isClosed_Icc isClosed_Icc
      · exact (p.continuous_extend.comp (continuous_const.mul continuous_id)).continuousOn.congr e1
      · refine (A.cont.comp (f := fun s : ℝ => 2 * s - 1) (by fun_prop) fun s hs => ?_).congr fun s hs => e2 s hs.1
        have := ht.2
        exact ⟨by linarith [hs.1], by linarith [hs.2]⟩
    have h2 : Icc 0 (1 / 2) ∪ Icc (1 / 2) ((t + 1) / 2) ∈ 𝓝[Ico 0 1] t := by
      filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (Iio_mem_nhds (show t < (t + 1) / 2 by linarith [ht.2]))]
        with s hs hs'
      rcases le_total s (1 / 2) with h | h
      · exact Or.inl ⟨hs.1, h⟩
      · exact Or.inr ⟨h, le_of_lt hs'⟩
    refine (h1 t ?_).mono_of_mem_nhdsWithin h2
    exact mem_of_mem_nhdsWithin ht h2
  · rw [e1 0 ⟨le_rfl, by norm_num⟩, mul_zero, p.extend_zero]
  · rcases le_total t (1 / 2) with h | h
    · rw [e1 t ⟨ht.1, h⟩, p.extend_apply ⟨by linarith [ht.1], by linarith⟩]
      exact hp _
    · rw [e2 t h]; exact A.mem _ ⟨by linarith, by linarith [ht.2]⟩
  · refine (A.lim.comp hm).congr' ?_
    filter_upwards [hev] with t ht
    rw [Function.comp_apply, e2 t ht]
  · refine (A.lim'.comp hm).congr' ?_
    filter_upwards [hev] with t ht
    rw [Function.comp_apply, e2 t ht]

/-- A straight path which ends at a boundary point. -/
theorem seg_tend (a b : ℂ) : Tendsto (fun t : ℝ => a + t * (b - a)) (𝓝[<] 1) (𝓝 b) := by
  have : ContinuousAt (fun t : ℝ => a + t * (b - a)) 1 := by fun_prop
  have h := this.tendsto
  norm_num at h
  exact h.mono_left nhdsWithin_le_nhds

/-- Equal signs. -/
def Sg (x y : ℝ) : Prop := 0 < x ∧ 0 < y ∨ x < 0 ∧ y < 0

theorem Sg.of_ray {s : Side} {x y : ℝ} (hx : x ∈ s.ray) (hy : y ∈ s.ray) : Sg x y := by
  have h1 : 0 < s.sign * x := hx
  have h2 : 0 < s.sign * y := hy
  cases s <;> simp only [Side.sign] at h1 h2
  · exact Or.inr ⟨by linarith, by linarith⟩
  · exact Or.inl ⟨by linarith, by linarith⟩

theorem Sg.ne {x y : ℝ} (h : Sg x y) : x ≠ 0 ∧ y ≠ 0 := by
  rcases h with ⟨a, b⟩ | ⟨a, b⟩
  · exact ⟨a.ne', b.ne'⟩
  · exact ⟨a.ne, b.ne⟩

/-- Two accesses with equal sides are in the same order if zero is an access. -/
theorem order {O : Set ℂ} {N N' : ℂ → ℂ} {w : ℂ} {γ₀ γ γ' : ℝ → ℂ} {x y x' y' : ℝ} (h : Duo O N N')
    (A₀ : Acc O N N' w γ₀ 0 0) (A : Acc O N N' w γ x y) (A' : Acc O N N' w γ' x' y') (hs : Sg x y) (hs' : Sg x' y')
    (hx : x ≠ x') (hy : y ≠ y') : x < x' ↔ y < y' := by
  have h1 := cyc h A₀ A A' hs.ne.1.symm hx hs'.ne.1 hs.ne.2.symm hy hs'.ne.2
  rcases hs with ⟨a, b⟩ | ⟨a, b⟩ <;> rcases hs' with ⟨a', b'⟩ | ⟨a', b'⟩
  · simpa [a, b, a', b', a.le, b.le, a'.le, b'.le, not_lt.2 a'.le, not_lt.2 b'.le] using h1
  · exact ⟨fun h => absurd h (by linarith), fun h => absurd h (by linarith)⟩
  · exact ⟨fun _ => by linarith, fun _ => by linarith⟩
  · simpa [a, b, a', b', not_lt.2 a.le, not_lt.2 b.le] using h1

/-! ### The two partitions of a comparison -/

variable {n : ℕ} {P P' : Partition n} {N : ℕ} {B δ k : ℝ}

theorem sameReading_symm {a b : ChordData} {u v : Sph} (h : a.sameReading b u v) : b.sameReading a v u := by
  rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨s, x, hx, y, hy, h1, h2, h3⟩
  · exact Or.inl ⟨h2, h1⟩
  · exact Or.inr (Or.inl ⟨h2, h1⟩)
  · exact Or.inr (Or.inr ⟨s, y, hy, x, hx, h2, h1, h3.symm⟩)

/-- What a comparison says about its two partitions at the gates. -/
structure Pr (P P' : Partition n) (N : ℕ) (B δ : ℝ) : Prop where
  v : P.valid N B δ
  v' : P'.valid N B δ
  pl : ∀ i, EqOn (P.place i) (P'.place i) withRails
  co : EqOn (P.d.f ∘ P.core) (P'.d.f ∘ P'.core) (closure half)
  rd : ∀ i, ∀ z ∈ withRails \ rect, P.d.sameReading P'.d (P.gate i z) (P'.gate i z)

theorem Pr.symm (h : Pr P P' N B δ) : Pr P' P N B δ :=
  ⟨h.v', h.v, fun i z hz => (h.pl i hz).symm, fun z hz => (h.co hz).symm, fun i z hz => sameReading_symm (h.rd i z hz)⟩

theorem Pr.of {C : Comparison n} (h : C.valid N B δ) : Pr C.before C.alt N B δ :=
  ⟨h.2.2.2.1 false, h.2.2.2.1 true, h.2.2.2.2.1, h.2.2.1.1, h.2.2.2.2.2⟩

theorem realPt_inj {x y : ℝ} (h : realPt x = realPt y) : x = y := by
  have := pt_inj (show pt _ = pt _ from h); exact_mod_cast this

/-- The physical points in both domains. -/
def Dc (P P' : Partition n) : Set ℂ := dm P.d ∩ dm P'.d

theorem Pr.duo (h : Pr P P' N B δ) : Duo (Dc P P') (nc P.d) (nc P'.d) where
  op := (dm_open h.v.1).inter (dm_open h.v'.1)
  d := (nc_cht h.v.1).diff.mono inter_subset_left
  d' := (nc_cht h.v'.1).diff.mono inter_subset_right
  i := (nc_cht h.v.1).inj.mono inter_subset_left
  i' := (nc_cht h.v'.1).inj.mono inter_subset_right
  u z hz := (nc_cht h.v.1).up z hz.1
  u' z hz := (nc_cht h.v'.1).up z hz.2

/-- The point of the core in the plane. -/
def ce (P : Partition n) (z : ℂ) : ℂ := value (P.core (pt z))

theorem ce_mem (h : P.valid N B δ) {z : ℂ} (hz : z ∈ H) : ce P z ∈ H ∧ P.core (pt z) = pt (ce P z) := by
  obtain ⟨w, hw, e⟩ := core_half h (mem_image_of_mem pt hz)
  have : ce P z = w := by unfold ce; rw [← e]; rfl
  exact ⟨this ▸ hw, by rw [this, e]⟩

theorem Pr.ce_eq (h : Pr P P' N B δ) {z : ℂ} (hz : z ∈ H) : fc P.d (ce P z) = fc P'.d (ce P' z) := by
  have h1 := h.co (subset_closure (mem_image_of_mem pt hz))
  simp only [Function.comp_apply] at h1
  rw [(ce_mem h.v hz).2, (ce_mem h.v' hz).2, (fc_pt h.v.1 (ce_mem h.v hz).1).1,
    (fc_pt h.v'.1 (ce_mem h.v' hz).1).1] at h1
  exact pt_inj h1

theorem ce_cont (h : P.valid N B δ) : ContinuousOn (ce P) H := fun z hz => by
  have h1 : ContinuousWithinAt (fun z => P.core (pt z)) H z :=
    ((core_cont h).mono subset_closure).comp pt_open.continuous.continuousOn (mapsTo_image _ _) z hz
  refine (N4_5.continuousAt_value ?_).comp_continuousWithinAt h1
  rw [(ce_mem h hz).2]; exact OnePoint.coe_ne_infty _

end IGBlueprint.Lib.N11_3Fin
