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

theorem Pr.gf_dc (h : Pr P P' N B δ) (i : Fin n) {z : ℂ} (hz : z ∈ box J 0 1) : gf P i z ∈ Dc P P' :=
  ⟨gf_mem h.v i hz, by rw [gf_congr h.pl i hz]; exact gf_mem h.v' i hz⟩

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

/-- **Zero is an access from the center of each gate.** -/
theorem Pr.zero (h : Pr P P' N B δ) (i : Fin n) :
    ∃ γ, Acc (Dc P P') (nc P.d) (nc P'.d) (gf P i rCenter) γ 0 0 := by
  have hv : ∀ t ∈ Ico (0 : ℝ) 1, (Complex.I * (1 - t) : ℂ) ∈ H := fun t ht => by
    show 0 < (Complex.I * (1 - t) : ℂ).im
    simp; exact ht.2
  have hmem : ∀ z ∈ H, fc P.d (ce P z) ∈ Dc P P' := fun z hz =>
    ⟨mem_image_of_mem _ (ce_mem h.v hz).1, by rw [h.ce_eq hz]; exact mem_image_of_mem _ (ce_mem h.v' hz).1⟩
  have hc : ContinuousOn (fun z => fc P.d (ce P z)) H :=
    (fc_diff h.v.1).continuousOn.comp (ce_cont h.v) fun z hz => (ce_mem h.v hz).1
  have hlim : ∀ {Q : Partition n}, Q.valid N B δ → Tendsto (fun t : ℝ => ce Q (Complex.I * (1 - t))) (𝓝[<] 1)
      (𝓝 ((0 : ℝ) : ℂ)) := fun {Q} hQ => by
    have h0 : pt 0 ∈ closure half := by
      have h1 : (0 : ℂ) ∈ closure H := by
        have : closure H = {z : ℂ | 0 ≤ z.im} := Complex.closure_setOfPred_lt_im 0
        rw [this]; simp
      exact image_closure_subset_closure_image pt_open.continuous (mem_image_of_mem _ h1)
    have h1 : ContinuousAt value (Q.core (pt 0)) := N4_5.continuousAt_value (by
      rw [core_zero hQ]; exact OnePoint.coe_ne_infty _)
    have h2 : Tendsto (fun t : ℝ => pt (Complex.I * (1 - t))) (𝓝[<] 1) (𝓝[closure half] (pt 0)) := by
      refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
      · have : ContinuousAt (fun t : ℝ => pt (Complex.I * (1 - t))) 1 :=
          pt_open.continuous.continuousAt.comp (by fun_prop)
        have h := this.tendsto
        norm_num at h
        exact h.mono_left nhdsWithin_le_nhds
      · filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (Ioi_mem_nhds (zero_lt_one (α := ℝ)))] with t ht ht'
        exact subset_closure (mem_image_of_mem _ (hv t ⟨le_of_lt ht', ht⟩))
    have h3 := h1.tendsto.comp ((core_cont hQ _ h0).tendsto.comp h2)
    rw [core_zero hQ, value_pt, ← Complex.ofReal_zero] at h3
    exact h3
  have hacc : Acc (Dc P P') (nc P.d) (nc P'.d) (fc P.d (ce P (Complex.I * (1 - (0 : ℝ)))))
      (fun t => fc P.d (ce P (Complex.I * (1 - t)))) 0 0 := by
    refine ⟨hc.comp (f := fun t : ℝ => (Complex.I * (1 - t) : ℂ)) (by fun_prop) hv, by simp, fun t ht => hmem _ (hv t ht), ?_, ?_⟩
    · refine (hlim h.v).congr' ?_
      filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (Ioi_mem_nhds (zero_lt_one (α := ℝ)))] with t ht ht'
      exact (nc_fc h.v.1 (ce_mem h.v (hv t ⟨le_of_lt ht', ht⟩)).1).symm
    · refine (hlim h.v').congr' ?_
      filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (Ioi_mem_nhds (zero_lt_one (α := ℝ)))] with t ht ht'
      have ht0 := hv t ⟨le_of_lt ht', ht⟩
      show ce P' _ = nc P'.d (fc P.d (ce P _))
      rw [h.ce_eq ht0, nc_fc h.v'.1 (ce_mem h.v' ht0).1]
  refine acc_pre ?_ hacc
  have hz0 : (⟨-1, 1 / 2⟩ : ℂ) ∈ box J 0 1 := ⟨mem_J.2 (by norm_num), by norm_num, by norm_num⟩
  obtain ⟨y, ⟨w, hw, rfl⟩, hy⟩ := (h.v.2.2.2.2.2.2 i ⟨-1, 1 / 2⟩ (rect_eq ▸ hz0)).2 (by norm_num)
  have h1 : ce P w = gp P i ⟨-1, 1 / 2⟩ := by unfold ce gp; rw [hy]
  have hp : gf P i ⟨-1, 1 / 2⟩ ∈ (fun z => fc P.d (ce P z)) '' H := ⟨w, hw, by
    simp only; rw [h1, gf_eq h.v i (box_tall hz0)]⟩
  refine JoinedIn.trans (y := gf P i ⟨-1, 1 / 2⟩) ?_ ?_
  · exact joined h.duo.op ((convex_box (convex_Ioo _ _) 0 1).isPreconnected.image _ (gf_diff h.v i).continuousOn)
      (by rintro _ ⟨z, hz, rfl⟩; exact h.gf_dc i hz) (mem_image_of_mem _ center_box) (mem_image_of_mem _ hz0)
  · exact joined h.duo.op ((convex_halfSpace_im_gt 0).isPreconnected.image _ hc)
      (by rintro _ ⟨z, hz, rfl⟩; exact hmem z hz) hp (mem_image_of_mem _ (hv 0 ⟨le_rfl, zero_lt_one⟩))

/-- **The points of the rails are accesses.** -/
theorem Pr.rail (h : Pr P P' N B δ) (i : Fin n) {p : ℂ} (h1 : p.re ∈ J) (h2 : p.im = 0 ∨ p.im = 1) :
    ∃ γ, Acc (Dc P P') (nc P.d) (nc P'.d) (gf P i rCenter) γ (gp P i p).re (gp P' i p).re := by
  have hbx : ∀ t ∈ Ico (0 : ℝ) 1, rCenter + t * (p - rCenter) ∈ box J 0 1 := fun t ht => by
    have a1 := mem_J.1 h1
    have ha : rCenter.re = 0 ∧ rCenter.im = 1 / 2 := by constructor <;> simp [rCenter]
    refine ⟨mem_J.2 ?_, ?_⟩
    · have : (rCenter + t * (p - rCenter)).re = t * p.re := by simp [ha.1]
      rw [this, abs_mul, abs_of_nonneg ht.1]
      exact (mul_le_of_le_one_left (abs_nonneg _) ht.2.le).trans_lt a1
    · have : (rCenter + t * (p - rCenter)).im = 1 / 2 + t * (p.im - 1 / 2) := by simp [ha.2]
      rw [this]
      have := ht.1; have := ht.2
      rcases h2 with h2 | h2 <;> rw [h2] <;> constructor <;> linarith
  have hlim : ∀ {Q : Partition n}, Q.valid N B δ → Tendsto (fun t : ℝ => gp Q i (rCenter + t * (p - rCenter))) (𝓝[<] 1)
      (𝓝 (((gp Q i p).re : ℝ) : ℂ)) := fun {Q} hQ => by
    have e : (((gp Q i p).re : ℝ) : ℂ) = gp Q i p :=
      Complex.ext (by simp) (by rw [Complex.ofReal_im, (gp_rail hQ i).real p h1 h2])
    rw [e]
    refine (((gp_rail hQ i).cont p (rail_tall h1 h2)).mono box_tall).tendsto.comp
      (tendsto_nhdsWithin_iff.2 ⟨seg_tend _ _, ?_⟩)
    filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (Ioi_mem_nhds (zero_lt_one (α := ℝ)))] with t ht ht'
    exact hbx t ⟨le_of_lt ht', ht⟩
  refine ⟨fun t => gf P i (rCenter + t * (p - rCenter)), ⟨?_, by simp, fun t ht => h.gf_dc i (hbx t ht), ?_, ?_⟩⟩
  · exact (gf_diff h.v i).continuousOn.comp (f := fun t : ℝ => rCenter + t * (p - rCenter)) (by fun_prop) hbx
  · refine (hlim h.v).congr' ?_
    filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (Ioi_mem_nhds (zero_lt_one (α := ℝ)))] with t ht ht'
    exact (nc_gf h.v i (hbx t ⟨le_of_lt ht', ht⟩)).symm
  · refine (hlim h.v').congr' ?_
    filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (Ioi_mem_nhds (zero_lt_one (α := ℝ)))] with t ht ht'
    show _ = nc P'.d (gf P i _)
    rw [gf_congr h.pl i (hbx t ⟨le_of_lt ht', ht⟩), nc_gf h.v' i (hbx t ⟨le_of_lt ht', ht⟩)]

theorem Pr.rail_sg (h : Pr P P' N B δ) (i : Fin n) {p : ℂ} (h1 : p.re ∈ J) (h2 : p.im = 0 ∨ p.im = 1) :
    Sg (gp P i p).re (gp P' i p).re ∧ P.d.w.heights k (gp P i p).re = P'.d.w.heights k (gp P' i p).re := by
  have hr : p ∈ withRails \ rect := ⟨withRails_eq ▸ rail_tall h1 h2, by
    rw [rect_eq]; rintro ⟨-, h3, h4⟩; rcases h2 with h | h <;> linarith⟩
  have h3 := h.rd i p hr
  refine ⟨?_, same_heights h.v h.v' i h1 h2 h3⟩
  obtain ⟨s, a1, a2, a3⟩ := rail_pt h.v i h1 h2
  obtain ⟨s', a1', a2', a3'⟩ := rail_pt h.v' i h1 h2
  rw [a2, a2'] at h3
  rcases h3 with ⟨hs, -⟩ | ⟨hs, -⟩ | ⟨t, x, hx, y, hy, e1, e2, e3⟩
  · exact absurd hs (OnePoint.coe_ne_infty _)
  · have h0 : (gp P i p).re = 0 := realPt_inj (hs.trans (by simp [realPt]))
    rw [h0] at a1
    have : (0 : ℝ) < s.sign * 0 := a1
    simp at this
  · rw [realPt_inj e1, realPt_inj e2]; exact Sg.of_ray hx hy

end IGBlueprint.Lib.N11_3Fin
