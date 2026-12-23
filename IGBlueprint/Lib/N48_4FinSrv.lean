import IGBlueprint.Lib.N48_4FinEnd
import IGBlueprint.Lib.N36_2FinUni
import IGBlueprint.Lib.N36_2FinLnk
import IGBlueprint.Lib.N8_4FinSmall
import IGBlueprint.Lib.WindSwapBase

/-!
# Node 48.4: the survivors in one disk of the past

`Blk c f C a θ`: the disk `C` with the chart `f`; the curve `a` is the contour `c` in this chart, at the times `θ s`. `Cho a b Q`: the chord
`b` is the projection of `a` to the closing end, and it covers the real line. `Door c f θ`: near the closing end the boundary of the disk
has points which the past visits only in this disk and which are visited again after the target.

`Blk.surv`: at a time in the block, the component of the target off the past of the contour is, in the disk, the component of the closing
end off the past of `a`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real

namespace IGBlueprint.Lib.N48_4Fin

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N36_2Fin
open IGBlueprint.Lib.N34_5Fin (Geo Sites)

local notation "I" => unitInterval

/-- **One disk of the past.** The target is the origin. -/
structure Blk (c : Contour) (f : SphereMap) (C : Set ℂ) (a : Curve) (θ : I → ℝ) : Prop where
  opn : IsOpen C
  mono : StrictMono θ
  cont : Continuous θ
  eq : ∀ s : I, f (a.run s) = pt (c.η (θ s))
  ran : ∀ t ≤ c.through 0, c.η t ∈ C → t ∈ range θ
  lt : ∀ s, θ s < c.through 0
  unif : IsUniformization f half (pt '' C)
  cf : ContinuousOn f (closure half)
  bd : ∀ x ∈ closure half, f x ∈ pt '' C → x ∈ half
  cnt : ∀ p, {x ∈ closure half | f x = p}.Countable
  trace : a.trace = closure half
  start : a.run 0 = pt 0
  dense : ∀ s t : I, s < t → ∃ r : I, s < r ∧ r < t ∧ a.run r ∈ half

/-- **The chord of a disk**: the projection of the block to the closing end. -/
structure Cho (a b : Curve) (Q : ℝ → ℝ) : Prop where
  prj : Prj a b pole 1 Q
  real : ∀ x : ℝ, realPt x ∈ b.trace

/-- Boundary points near the closing end which the past visits in this disk only. -/
def Door (c : Contour) (f : SphereMap) (θ : I → ℝ) : Prop := ∀ r : ℝ, ∃ x : ℝ, r < |x| ∧
  (∀ y ∈ closure half, f y = f (realPt x) → y = realPt x) ∧
  (∀ t ≤ c.through 0, pt (c.η t) = f (realPt x) → t ∈ range θ) ∧ ∃ t > c.through 0, pt (c.η t) = f (realPt x)

variable {c : Contour} {f : SphereMap} {C : Set ℂ} {a b : Curve} {θ : I → ℝ} {Q : ℝ → ℝ}

theorem real_mem (x : ℝ) : realPt x ∈ closure half := N9_8.realPt_mem_closure_half x

theorem pole_mem : pole ∈ closure half := N1_2.onAxis_mem_closure_half N1_2.onAxis_pole

theorem pole_ne_real (x : ℝ) : realPt x ≠ pole := OnePoint.coe_ne_infty _

/-- A point of the boundary of the half-plane. -/
theorem bdry_cases {x : Sph} (hx : x ∈ closure half) (h : x ∉ half) : x = pole ∨ ∃ r : ℝ, x = realPt r := by
  induction x using OnePoint.rec with
  | infty => exact .inl rfl
  | coe w =>
    right
    have h1 : 0 ≤ w.im := N8_4Fin.half_pt.1 hx
    have h2 : ¬ 0 < w.im := fun h' => h ⟨w, h', rfl⟩
    exact ⟨w.re, congrArg pt (Complex.ext rfl (by simp; linarith))⟩

/-- **The projection is in the component of the target**: a point of the projection after the time of `s` is in the closure of the
component at the time `s`. -/
theorem after (h : Prj a b pole 1 Q) {s τ : ℝ} (hs : s ∈ Icc (0:ℝ) 1) (hτ : τ ∈ Icc (0:ℝ) 1) (hlt : Q s < Q τ) :
    b.run (Q τ) ∈ closure (Sv (Past a s) pole) := by
  set S : Set ℝ := Icc 0 1 ∩ Q ⁻¹' {Q τ} with hS
  have hSc : IsCompact S := isCompact_Icc.of_isClosed_subset (h.contQ.preimage_isClosed_of_isClosed isClosed_Icc isClosed_singleton)
    inter_subset_left
  obtain ⟨m, hm, hmin⟩ := hSc.exists_isLeast ⟨τ, hτ, rfl⟩
  have e : Q m = Q τ := hm.2
  have hsm : s < m := by
    by_contra hn
    have := h.mono hm.1 hs (not_lt.1 hn)
    linarith
  have hl : ∀ r ∈ Icc (0:ℝ) 1, r < m → Q r < Q m := fun r hr hrm =>
    lt_of_le_of_ne (h.mono hr hm.1 hrm.le) fun h' => absurd (hmin ⟨hr, h'.trans e⟩) (not_le.2 hrm)
  have h1 : a.run m = b.run (Q m) := h.run m hm.1 fun r hr u hu h2 h3 h4 => by
    have := hl r hr h2
    have := h.mono hm.1 hu h3.le
    linarith
  rw [← e, ← h1]
  rcases hm.1.2.eq_or_lt with rfl | hm1
  · rw [h.at_]
    exact (exists_cell (isClosed_past a s) pole_mem (h.not_mem hsm)).mem_closure
  rw [mem_closure_iff]
  intro O hO hmO
  have hO' : a.run ⁻¹' O ∈ 𝓝 m := (N17_2Window.continuous_run a).continuousAt.preimage_mem_nhds (hO.mem_nhds hmO)
  obtain ⟨ε, hε, hb⟩ := Metric.mem_nhds_iff.1 hO'
  obtain ⟨r, r1, r2⟩ := exists_between (max_lt hsm (show m - ε < m by linarith))
  have r3 := (le_max_left _ _).trans_lt r1
  have r4 := (le_max_right _ _).trans_lt r1
  have hr : r ∈ Icc (0:ℝ) 1 := ⟨hs.1.trans r3.le, r2.le.trans hm.1.2⟩
  have hra : pole ∉ Past a r := h.not_mem (r2.trans_le hm.1.2)
  have hma : pole ∉ Past a m := h.not_mem hm1
  have hne : Sv (Past a r) pole ≠ Sv (Past a m) pole := fun h' => (hl r hr r2).ne ((h.inj r hr m hm.1).2 h')
  have hsub : Sv (Past a m) pole ⊆ Sv (Past a r) pole :=
    sv_anti (isClosed_past a r) (isClosed_past a m) (past_mono a r2.le) pole_mem
  have c1 := exists_cell (isClosed_past a r) pole_mem hra
  have c2 := exists_cell (isClosed_past a m) pole_mem hma
  obtain ⟨p, hp, hf⟩ : (Sv (Past a r) pole ∩ frontier (Sv (Past a m) pole)).Nonempty := by
    by_contra hn
    refine hne (Subset.antisymm ?_ hsub)
    refine N29_8Lens.sub_of_frontier c1.conn ?_ (disjoint_iff_inter_eq_empty.2 (not_nonempty_iff_eq_empty.1 hn))
    obtain ⟨p, hp⟩ := c2.nonempty
    exact ⟨p, hsub hp, hp⟩
  obtain ⟨⟨x, hx, rfl⟩, h4⟩ := visited (isClosed_past a r) (isClosed_past a m) pole_mem hra hma hp hf
  have hxr : r < x := by
    by_contra hn
    exact h4 ⟨x, ⟨hx.1, not_lt.1 hn⟩, rfl⟩
  refine ⟨a.run x, hb ?_, sv_anti (isClosed_past a s) (isClosed_past a r) (past_mono a r3.le) pole_mem hp⟩
  rw [Metric.mem_ball, Real.dist_eq, abs_lt]
  constructor <;> linarith [hx.2]

theorem Q_one (h : Prj a b pole 1 Q) : Q 1 = 1 := by
  have h1 : (1:ℝ) ∈ Q '' Icc 0 1 := h.img ▸ ⟨zero_le_one, le_rfl⟩
  obtain ⟨t, ht, e⟩ := h1
  have := h.mono ht ⟨zero_le_one, le_rfl⟩ ht.2
  exact le_antisymm (h.mapsQ ⟨zero_le_one, le_rfl⟩).2 (e ▸ this)

/-- **Each boundary point which is not yet visited is at the component of the closing end.** -/
theorem Cho.bdry (h : Cho a b Q) {s : ℝ} (hs : s ∈ Icc (0:ℝ) 1) {ξ : Sph} (hξ : ξ ∈ closure half) (hn : ξ ∉ half)
    (hv : ξ ∉ Past a s) : ξ ∈ closure (Sv (Past a s) pole) := by
  rcases bdry_cases hξ hn with rfl | ⟨x, rfl⟩
  · exact (exists_cell (isClosed_past a s) pole_mem hv).mem_closure
  obtain ⟨ρ, hρ, e⟩ := h.real x
  have hρ' : ρ ∈ Q '' Icc 0 1 := h.prj.img.symm ▸ hρ
  obtain ⟨τ, hτ, rfl⟩ := hρ'
  rw [← e]
  refine after h.prj hs hτ ?_
  by_contra hc
  exact hv (h.prj.past_sub hs ⟨Q τ, ⟨hρ.1, not_lt.1 hc⟩, e⟩)

namespace Blk

section
variable (B : Blk c f C a θ)
include B

theorem inC {p : Sph} (hp : p ∈ half) : f p = pt (value (f p)) ∧ value (f p) ∈ C := by
  obtain ⟨w, hw, e⟩ := B.unif.2.2.1.mapsTo hp
  rw [← e]; exact ⟨rfl, hw⟩

/-- A point of the disk is in the past only if its coordinate is in the past of `a`. -/
theorem past_iff {s : I} {p : Sph} (hp : p ∈ half) : value (f p) ∈ c.η '' Iic (θ s) ↔ p ∈ Past a s := by
  obtain ⟨e, h1⟩ := B.inC hp
  constructor
  · rintro ⟨t, ht, h⟩
    have ht : t ≤ θ s := ht
    obtain ⟨r, rfl⟩ := B.ran t (ht.trans (B.lt s).le) (h ▸ h1)
    have h2 : f (a.run r) = f p := by rw [B.eq, h, ← e]
    have h3 : a.run r ∈ half := B.bd _ (B.trace ▸ ⟨r, r.2, rfl⟩) (by rw [h2, e]; exact ⟨_, h1, rfl⟩)
    exact ⟨r, ⟨r.2.1, B.mono.le_iff_le.1 ht⟩, B.unif.2.2.1.injOn h3 hp h2⟩
  · rintro ⟨r, hr, rfl⟩
    refine ⟨θ ⟨r, hr.1, hr.2.trans s.2.2⟩, B.mono.monotone hr.2, ?_⟩
    have := B.eq ⟨r, hr.1, hr.2.trans s.2.2⟩
    show _ = value (f (a.run r))
    rw [show f (a.run r) = _ from this]; rfl

/-- The past of `a` is mapped to the past of the contour. -/
theorem past_im {s : I} {p : Sph} (hp : p ∈ Past a s) : ∃ t ≤ θ s, f p = pt (c.η t) := by
  obtain ⟨r, hr, rfl⟩ := hp
  exact ⟨_, B.mono.monotone (show (⟨r, hr.1, hr.2.trans s.2.2⟩ : I) ≤ s from hr.2), B.eq ⟨r, hr.1, hr.2.trans s.2.2⟩⟩

end

/-- **An inverse branch of the chart.** -/
theorem inv (B : Blk c f C a θ) : ∃ g : ℂ → Sph, ContinuousOn g C ∧ ∀ w ∈ C, g w ∈ half ∧ f (g w) = pt w := by
  have hb := B.unif.2.2.1
  have hV : pole ∉ pt '' C := by rintro ⟨w, -, e⟩; exact OnePoint.coe_ne_infty _ e
  refine ⟨fun w => Function.invFunOn f half (pt w), ?_, fun w hw => ?_⟩
  · intro w hw
    have hm := Function.invFunOn_mem (hb.surjOn ⟨w, hw, rfl⟩)
    have he := Function.invFunOn_eq (hb.surjOn ⟨w, hw, rfl⟩)
    refine ContinuousAt.continuousWithinAt fun O hO => ?_
    obtain ⟨O', o1, o2, o3⟩ := mem_nhds_iff.1 hO
    obtain ⟨z, hz, ez⟩ := hm
    have h1 : IsOpen (H ∩ pt ⁻¹' O') := openH.inter (o2.preimage OnePoint.continuous_coe)
    have h2 := (N36_2Fin.open_img B.unif hV h1 inter_subset_left).preimage OnePoint.continuous_coe
    refine mem_map.2 (mem_of_superset (h2.mem_nhds (x := w) ⟨pt z, ⟨z, ⟨hz, ?_⟩, rfl⟩, ?_⟩) ?_)
    · show pt z ∈ O'; rw [ez]; exact o3
    · rw [ez]; exact he
    · rintro w' ⟨_, ⟨z', ⟨hz', hz''⟩, rfl⟩, e'⟩
      have h3 : Function.invFunOn f half (pt w') = pt z' :=
        (congrArg (Function.invFunOn f half) e'.symm).trans (hb.injOn.leftInvOn_invFunOn ⟨z', hz', rfl⟩)
      show Function.invFunOn f half (pt w') ∈ O
      rw [h3]; exact o1 hz''
  · exact ⟨Function.invFunOn_mem (hb.surjOn ⟨w, hw, rfl⟩), Function.invFunOn_eq (hb.surjOn ⟨w, hw, rfl⟩)⟩

theorem near_pole {N : Set Sph} (hN : IsOpen N) (h : pole ∈ N) : ∃ r : ℝ, ∀ x : ℝ, r < |x| → realPt x ∈ N := by
  have h1 : IsCompact (pt ⁻¹' N)ᶜ := (OnePoint.isOpen_iff_of_mem h).1 hN |>.2
  obtain ⟨r, hr⟩ := h1.isBounded.subset_closedBall 0
  refine ⟨r, fun x hx => ?_⟩
  by_contra hn
  have := hr (show (x:ℂ) ∈ (pt ⁻¹' N)ᶜ from hn)
  rw [Metric.mem_closedBall, dist_zero_right, Complex.norm_real, Real.norm_eq_abs] at this
  linarith

/-- The contour enters the closure of each set which it visits up to the target. -/
def Conv (c : Contour) : Prop := ∀ (t : ℝ) (U : Set ℂ), IsComp (c.η '' Iic t)ᶜ U → ∀ a b x y : ℝ, c.η a ∈ U → c.η b ∈ U →
  a < x → x < y → y < b → ∃ r, x < r ∧ r < y ∧ c.η r ∈ U

/-- The target is visited once in the past. -/
def First (c : Contour) : Prop := c.η (c.through 0) = 0 ∧ ∀ t < c.through 0, c.η t ≠ 0

/-- The part in the disk. -/
theorem surv_sub (B : Blk c f C a θ) (K : Cho a b Q) (D : Door c f θ) (hA : c.atArea) (h0 : First c) (hu : Conv c) {s : I} (hs : (s:ℝ) < 1) {p : Sph}
    (hV : p ∈ Sv (Past a s) pole) : value (f p) ∈ rm c 0 (θ s) := by
  have hcl := isClosed_past a s
  have hpole : pole ∉ Past a s := K.prj.not_mem hs
  have hc := exists_cell hcl pole_mem hpole
  have hcη : Continuous c.η := hA.1.1
  set V := Sv (Past a s) pole with hVd
  obtain ⟨N, n1, n2, n3⟩ := hc.near
  obtain ⟨r, hr⟩ := near_pole (n1.inter hcl.isOpen_compl) ⟨n2, hpole⟩
  obtain ⟨x, x1, x2, x3, t, ht, hx⟩ := D r
  obtain ⟨x4, x5⟩ := hr x x1
  have hξ : realPt x ∈ closure V := by
    rw [mem_closure_iff]
    intro O hO hxO
    obtain ⟨y, y1, y2⟩ := mem_closure_iff.1 (real_mem x) _ (hO.inter n1) ⟨hxO, x4⟩
    exact ⟨y, y1.1, n3 ⟨y1.2, y2⟩⟩
  have hw : c.η t ∈ (c.η '' Iic (θ s))ᶜ := by
    rintro ⟨t', ht', e⟩
    have ht' : t' ≤ θ s := ht'
    obtain ⟨r', rfl⟩ := x3 t' (ht'.trans (B.lt s).le) ((congrArg pt e).trans hx)
    have h1 := x2 (a.run r') (B.trace ▸ ⟨r', r'.2, rfl⟩) (by rw [B.eq, e, hx])
    exact x5 (h1 ▸ ⟨r', ⟨r'.2.1, B.mono.le_iff_le.1 ht'⟩, rfl⟩)
  have hVh : V ⊆ half := hc.sub.trans sdiff_subset
  -- the image of the component
  have hE : ContinuousOn (value ∘ f) (insert (realPt x) V) := by
    intro y hy
    have hy1 : y ∈ closure half := by
      rcases hy with rfl | hy
      · exact real_mem x
      · exact subset_closure (hVh hy)
    have hy2 : f y ≠ pole := by
      rcases hy with rfl | hy
      · rw [← hx]; exact OnePoint.coe_ne_infty _
      · rw [(B.inC (hVh hy)).1]; exact OnePoint.coe_ne_infty _
    refine (WindSwap.continuousAt_value hy2).comp_continuousWithinAt ((B.cf y hy1).mono ?_)
    exact insert_subset (real_mem x) (hVh.trans subset_closure)
  have hP : IsPreconnected (insert (realPt x) V) :=
    hc.conn.subset_closure (subset_insert _ _) (insert_subset hξ subset_closure)
  have hwE : c.η t ∈ (value ∘ f) '' insert (realPt x) V := ⟨_, mem_insert _ _, by show value (f (realPt x)) = _; rw [← hx]; rfl⟩
  have hsub : (value ∘ f) '' insert (realPt x) V ⊆ (c.η '' Iic (θ s))ᶜ := by
    rintro _ ⟨y, rfl | hy, rfl⟩
    · show value (f (realPt x)) ∈ _; rw [← hx]; exact hw
    · exact fun h => (hc.sub hy).2 ((B.past_iff (hVh hy)).1 h)
  have hsub' := (hP.image _ hE).subset_connectedComponentIn hwE hsub
  have hpW : value (f p) ∈ rm c (c.η t) (θ s) := hsub' ⟨p, mem_insert_of_mem _ hV, rfl⟩
  have hpr : p ∈ a.trace := B.trace ▸ subset_closure (hVh hV)
  obtain ⟨r₀, hr₀, rfl⟩ := hpr
  have e₀ : f (a.run r₀) = pt (c.η (θ ⟨r₀, hr₀⟩)) := B.eq ⟨r₀, hr₀⟩
  rw [e₀] at hpW ⊢
  change c.η _ ∈ rm c (c.η t) (θ s) at hpW
  show c.η _ ∈ rm c 0 (θ s)
  -- the target is a limit of points of this component
  have h0n : (0:ℂ) ∈ (c.η '' Iic (θ s))ᶜ := fun ⟨t', ht', e⟩ => h0.2 t' (lt_of_le_of_lt ht' (B.lt s)) e
  have h0m : (0:ℂ) ∈ rm c 0 (θ s) := mem_connectedComponentIn h0n
  have hpre : c.η ⁻¹' rm c 0 (θ s) ∈ 𝓝 (c.through 0) :=
    hcη.continuousAt.preimage_mem_nhds (by rw [h0.1]; exact (rm_open hA 0 (θ s)).mem_nhds h0m)
  obtain ⟨ε, hε, hb⟩ := Metric.mem_nhds_iff.1 hpre
  have hlt := B.lt ⟨r₀, hr₀⟩
  obtain ⟨x', x1', x2'⟩ := exists_between (max_lt hlt (show c.through 0 - ε < c.through 0 by linarith))
  obtain ⟨y', y1', y2'⟩ := exists_between x2'
  obtain ⟨z, z1, z2, z3⟩ := hu (θ s) _ ⟨c.η t, hw, rfl⟩ _ t x' y' hpW (mem_connectedComponentIn hw)
    ((le_max_left _ _).trans_lt x1') y1' (y2'.trans ht)
  have z4 : c.η z ∈ rm c 0 (θ s) := hb (by
    rw [Metric.mem_ball, Real.dist_eq, abs_lt]
    constructor <;> linarith [(le_max_right _ _).trans_lt x1'])
  have z3 : c.η z ∈ rm c (c.η t) (θ s) := z3
  rw [rm_eq z4, ← rm_eq z3]
  exact hpW

/-- The part of the component of the target. -/
theorem surv_sup (B : Blk c f C a θ) (K : Cho a b Q) (hA : c.atArea) (h0 : First c) {s : I} (hs : (s:ℝ) < 1)
    {p : Sph} (hp : p ∈ half) (hU : value (f p) ∈ rm c 0 (θ s)) : p ∈ Sv (Past a s) pole := by
  have hcl := isClosed_past a s
  obtain ⟨g, g1, g2⟩ := B.inv
  obtain ⟨hpe, hpC⟩ := B.inC hp
  have hoU := rm_open hA 0 (θ s)
  have hpc : IsPathConnected (rm c 0 (θ s)) :=
    hoU.isConnected_iff_isPathConnected.1 ⟨⟨_, hU⟩, isPreconnected_connectedComponentIn⟩
  obtain ⟨γ, hγ⟩ := hpc.joinedIn _ hU _ (rm_self hU)
  have h0C : (0:ℂ) ∉ C := fun h => by
    obtain ⟨r, hr⟩ := B.ran _ le_rfl (h0.1.symm ▸ h)
    exact (B.lt r).ne hr
  set γ' : ℝ → ℂ := ⇑γ.extend with hγ'
  have cγ : Continuous γ' := γ.extend.continuous
  have hγU : ∀ t, γ' t ∈ rm c 0 (θ s) := fun t => hγ _
  set T : Set ℝ := Icc 0 1 ∩ γ' ⁻¹' Cᶜ with hT
  have hTc : IsCompact T := isCompact_Icc.inter_right (B.opn.isClosed_compl.preimage cγ)
  obtain ⟨e, he, hmin⟩ := hTc.exists_isLeast ⟨1, ⟨zero_le_one, le_rfl⟩, by
    show γ' 1 ∈ Cᶜ; rw [hγ', γ.extend_one]; exact h0C⟩
  have hin : ∀ t ∈ Ico 0 e, γ' t ∈ C := fun t ht => by
    by_contra hn
    exact absurd (hmin ⟨⟨ht.1, ht.2.le.trans he.1.2⟩, hn⟩) (not_le.2 ht.2)
  have hγ0 : γ' 0 = value (f p) := γ.extend_zero
  have he0 : 0 < e := lt_of_le_of_ne he.1.1 fun h => he.2 (by rw [← h, hγ0]; exact hpC)
  have hδ : ContinuousOn (g ∘ γ') (Ico 0 e) := g1.comp cγ.continuousOn hin
  obtain ⟨ξ, x1, x2, x3⟩ := lift_end (F := f) (K := closure half) (δ := g ∘ γ') (y := pt (γ' e)) isClosed_closure.isCompact B.cf he0 hδ
    (fun t ht => subset_closure (g2 _ (hin t ht)).1)
    (by
      have h1 : Tendsto (pt ∘ γ') (𝓝[<] e) (𝓝 (pt (γ' e))) := ((OnePoint.continuous_coe.comp cγ).tendsto e).mono_left nhdsWithin_le_nhds
      refine h1.congr' ?_
      filter_upwards [Ico_mem_nhdsLT he0] with t ht
      exact (g2 _ (hin t ht)).2.symm) (B.cnt _)
  have x4 : ξ ∉ half := fun h => by
    obtain ⟨e1, e2⟩ := B.inC h
    rw [x3] at e2
    exact he.2 e2
  have x5 : ξ ∉ Past a s := fun h => by
    obtain ⟨t, ht, e1⟩ := B.past_im h
    rw [x3] at e1
    exact rm_sub 0 (θ s) (hγU e) ⟨t, ht, (OnePoint.coe_injective e1).symm⟩
  have x6 := K.bdry s.2 x1 x4 x5
  have c1 := exists_cell hcl pole_mem (K.prj.not_mem hs)
  have x7 := c1.eq_of hcl x1 x5 x6
  obtain ⟨N, n1, n2, n3⟩ := (exists_cell hcl x1 x5).near
  -- the lift is in the rest of the half-plane
  have hgh : (g ∘ γ') '' Ico 0 e ⊆ half \ Past a s := by
    rintro _ ⟨t, ht, rfl⟩
    obtain ⟨g3, g4⟩ := g2 _ (hin t ht)
    refine ⟨g3, fun h => ?_⟩
    have := (B.past_iff g3).2 h
    rw [g4] at this
    exact rm_sub 0 (θ s) (hγU t) this
  have hpg : g (γ' 0) = p := by
    obtain ⟨g3, g4⟩ := g2 _ (hin 0 ⟨le_rfl, he0⟩)
    exact B.unif.2.2.1.injOn g3 hp (by rw [g4, hγ0, ← hpe])
  obtain ⟨t, t1, t2⟩ := ((x2.eventually (n1.mem_nhds n2)).and (Ico_mem_nhdsLT he0)).exists
  have h1 : (g ∘ γ') t ∈ Sv (Past a s) pole := x7 ▸ n3 ⟨t1, (g2 _ (hin t t2)).1⟩
  rw [c1.comp_eq h1]
  exact (isPreconnected_Ico.image _ hδ).subset_connectedComponentIn ⟨t, t2, rfl⟩ hgh ⟨0, ⟨le_rfl, he0⟩, hpg⟩

/-- **The survivors in one disk of the past.** -/
theorem surv (B : Blk c f C a θ) (K : Cho a b Q) (D : Door c f θ) (hA : c.atArea) (h0 : First c) (hu : Conv c) {s : I} (hs : (s:ℝ) < 1) {p : Sph}
    (hp : p ∈ half) : value (f p) ∈ rm c 0 (θ s) ↔ p ∈ Sv (Past a s) pole :=
  ⟨B.surv_sup K hA h0 hs hp, B.surv_sub K D hA h0 hu hs⟩

end Blk

end IGBlueprint.Lib.N48_4Fin
