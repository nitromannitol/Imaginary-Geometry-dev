import IGBlueprint.Lib.N51_3FinFlt

/-!
# Node 51.3: the projection to a seed, for one path

`One`: the loop of the cell of `z i` is the image of a curve `F` under the chart `f`, the rest of the branch after its cut is the image of `β`, and `F`
projects to `β`. `One.projects`: then the insertion projects to the branch.
-/

set_option autoImplicit false
noncomputable section
open Set Filter Topology
open scoped Classical

namespace IGBlueprint.Lib.N51_3Fin

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N17_3Fin (Clocked)
open IGBlueprint.Lib.N47_2Fin (Whole)
open IGBlueprint.Lib.N36_2Fin (Past Sv Prj sv_empty isClosed_past past_mono)
open IGBlueprint.Lib.N51_1Fin.Tre (trace_past atPoint_sub)

local notation "I" => unitInterval

theorem sv_ne {Q : Set Sph} (hQ : IsClosed Q) {x : Sph} (hx : x ∈ half) (hn : x ∉ Q) : (Sv Q x).Nonempty := by
  rw [sv_half hQ hx hn]; exact ⟨x, mem_connectedComponentIn ⟨hx, hn⟩⟩

theorem I_half : pt Complex.I ∈ half := ⟨_, I_mem, rfl⟩

structure One (Z : Curve) (t : ℕ → ℝ) (C : ℕ → Region) (b : ℕ → Curve) (X : Curve) (T : ℝ → ℝ) (S : Set Sph) (B : Sph → Curve) (e : BoundaryList)
    (v : Curve → ℝ) (c : ℕ → Curve) (a : ℕ → ℝ) (z : ℕ → ℂ) (i : ℕ) (r : Radial) (f : SphereMap) (F β : Curve) (τ : ℝ) (Q φ ψ : ℝ → ℝ) : Prop where
  flt : Flt Z t C b X T
  sit : ∀ i, Sit S B e Z v (c i) (a i) (z i)
  pos : ∀ i, t i = mt S B v (c i) (a i)
  cell : ∀ i, C i = ((c i).part 0 (a i)).atPoint (z i)
  same : ∀ i j, pt (z i) ∈ C j → t i = t j
  whole : Whole r
  rad : c i = r.path.map (diskToHalf (z i))
  tr : X.trace = closure half
  chart : Extended f half (C i)
  mid : f (pt Complex.I) = pt (z i)
  blk : b i = F.map f
  trF : F.trace = closure half
  clk : Clocked (F.map f) (f ∘ F.run) φ
  strict : StrictMonoOn φ I
  rest : (c i).part (a i) 1 = β.map f
  trβ : β.trace ⊆ closure half
  clk' : Clocked (β.map f) (f ∘ β.run) ψ
  prj : Prj F β (pt Complex.I) τ Q

namespace One

variable {Z X : Curve} {t : ℕ → ℝ} {C : ℕ → Region} {b : ℕ → Curve} {T : ℝ → ℝ} {S : Set Sph} {B : Sph → Curve} {e : BoundaryList} {v : Curve → ℝ}
  {c : ℕ → Curve} {a : ℕ → ℝ} {z : ℕ → ℂ} {i : ℕ} {r : Radial} {f : SphereMap} {F β : Curve} {τ : ℝ} {Q φ ψ : ℝ → ℝ}
  (h : One Z t C b X T S B e v c a z i r f F β τ Q φ ψ)
include h

theorem hz : z i ∈ H := (h.sit i).cut.hq

theorem zh : pt (z i) ∈ half := ⟨_, h.hz, rfl⟩

theorem amem : a i ∈ Icc 0 (a i) := ⟨(h.sit i).pos.le, le_rfl⟩

theorem csub : C i ⊆ half := by rw [h.cell i]; exact fun _ hx => (atPoint_sub hx).1

theorem cmem : pt (z i) ∈ C i := by rw [h.cell i]; exact (h.sit i).cut.mem

theorem coff : ∀ x ∈ C i, x ∉ Past (c i) (a i) := fun x hx => by
  rw [h.cell i] at hx
  have := (atPoint_sub hx).2
  rwa [trace_past _ (h.sit i).mem] at this

theorem free {σ : ℝ} (hσ : σ ∈ Ico (0:ℝ) 1) : pt (z i) ∉ Past (c i) σ := by rw [h.rad]; exact (branch_free h.whole h.hz hσ).1

theorem fin : (c i).run 1 = pt (z i) := by rw [h.rad]; exact (branch_free h.whole h.hz ⟨le_rfl, zero_lt_one⟩).2

theorem a1 : a i < 1 := lt_of_le_of_ne (h.sit i).mem.2 fun e' => h.coff _ h.cmem ⟨1, ⟨zero_le_one, e'.ge⟩, h.fin⟩

theorem lt : X.firstIn (C i) < X.lastIn (C i) := by
  obtain ⟨h1, h2, h3⟩ := h.flt.rng i
  refine lt_of_le_of_ne h2 fun e' => ?_
  have h4 := (h.flt.block i).1.2.2
  rw [show X.inBlock (C i) = X.part _ _ from rfl, N15_1.trace_part X h1 h2 h3, ← e', Icc_self, image_singleton] at h4
  have h5 : pt (z i) = X.run (X.firstIn (C i)) := h4.symm.subset (subset_closure h.cmem)
  rw [(h.flt.ends i).1, h.pos i, ((h.sit i).mt_run h.amem).2] at h5
  exact h.coff _ h.cmem ⟨a i, h.amem, h5.symm⟩

/-- The seed is visited in its block. -/
theorem vis {s : ℝ} (hs : s ∈ I) (hn : pt (z i) ∉ Past X s) : T s ≤ t i := by
  by_contra! hlt
  obtain ⟨h1, h2, h3⟩ := h.flt.rng i
  have h4 := (h.flt.block i).1.2.2
  rw [show X.inBlock (C i) = X.part _ _ from rfl, N15_1.trace_part X h1 h2 h3] at h4
  obtain ⟨y, hy, e'⟩ := h4.symm.subset (subset_closure h.cmem)
  have hyI : y ∈ I := ⟨h1.trans hy.1, hy.2.trans h3⟩
  have h5 : T y = t i := ((h.flt.block i).2.2 y hyI).2 hy
  refine hn ⟨y, ⟨hyI.1, not_lt.1 fun h6 => ?_⟩, e'⟩
  exact absurd (h.flt.clock.2.1 hs hyI h6.le) (not_le.2 (h5 ▸ hlt))

/-- The curves in the chart. -/
theorem link : ∃ R R' : ℝ → ℝ → Prop, Tail f (C i) X F (X.firstIn (C i)) (X.lastIn (C i)) R ∧ Tail f (C i) (c i) β (a i) 1 R' ∧
    (∀ x s x' s', R x s → R x' s' → x < x' → s < s') ∧
    (∀ x s, s ∈ Icc (X.firstIn (C i)) (X.lastIn (C i)) → R x s → (pt (z i) ∈ Past X s ↔ pt Complex.I ∈ Past F x) ∧
      (pt Complex.I ∉ Past F x → Sv (Past X s) (pt (z i)) = f '' Sv (Past F x) (pt Complex.I))) ∧
    ∀ ρ σ, σ ∈ Icc (a i) 1 → R' ρ σ → (pt (z i) ∈ Past (c i) σ ↔ pt Complex.I ∈ Past β ρ) ∧
      (pt Complex.I ∉ Past β ρ → Sv (Past (c i) σ) (pt (z i)) = f '' Sv (Past β ρ) (pt Complex.I)) := by
  obtain ⟨h1, h2, h3⟩ := h.flt.rng i
  have h4 : X.part (X.firstIn (C i)) (X.lastIn (C i)) = F.map f := (h.flt.block i).2.1.trans h.blk
  obtain ⟨R, hR, hR'⟩ := exists_tail h.chart h.csub h1 h.lt h3 h.trF.subset h4 (fun s h5 h6 h7 => by
    exact absurd (csInf_le ⟨0, fun _ h' => h'.1.1⟩ (show s ∈ X.inRegion (C i) from ⟨⟨h5, h6.le.trans (h2.trans h3)⟩, h7⟩)) (not_le.2 h6)) h.clk
  obtain ⟨R', hS, -⟩ := exists_tail h.chart h.csub (h.sit i).mem.1 h.a1 le_rfl h.trβ h.rest
    (fun s h5 h6 h7 => h.coff _ h7 ⟨s, ⟨h5, h6.le⟩, rfl⟩) h.clk'
  have con : ∀ {P : Set Sph}, Past (c i) (a i) ⊆ P → ∀ A : Set Sph, IsPreconnected A → f (pt Complex.I) ∈ A → A ⊆ half \ P → A ⊆ C i := by
    intro P hP A hA hm hAs
    rw [h.mid] at hm
    rw [h.cell i]
    refine hA.subset_connectedComponentIn hm fun x hx => ⟨(hAs hx).1, fun h' => (hAs hx).2 (hP ?_)⟩
    rwa [trace_past _ (h.sit i).mem] at h'
  refine ⟨R, R', hR, hS, hR' h.strict, fun x s hs hxs => ?_, fun ρ σ hσ hxs => ?_⟩
  · have hsI : s ∈ I := ⟨h1.trans hs.1, hs.2.trans h3⟩
    have h5 : Past (c i) (a i) ⊆ Past X s := by
      refine ((h.sit i).past_sub h.amem).trans ?_
      rw [← h.pos i, ← ((h.flt.block i).2.2 s hsI).2 hs]
      exact h.flt.sup hsI
    have := chart_sv h.chart h.csub (isClosed_past X s) (isClosed_past F x) (hR.past x s hxs) I_mem (con h5)
    rwa [h.mid] at this
  · have := chart_sv h.chart h.csub (isClosed_past (c i) σ) (isClosed_past β ρ) (hS.past ρ σ hxs) I_mem (con (past_mono _ hσ.1))
    rwa [h.mid] at this

/-- **The projection to the seed.** -/
theorem projects : X.projectsTo half (pt (z i)) (c i) := by
  obtain ⟨R, R', hR, hR', hlt, hX, hc⟩ := h.link
  obtain ⟨h1, h2, h3⟩ := h.flt.rng i
  have hbf := fun {s : ℝ} (hs : s ∈ I) (hs' : T s < t i) => h.flt.before h.sit h.pos h.cell h.same hs hs'
  have hbt : ∀ {s : ℝ}, s ∈ I → T s < t i → bt S B v (c i) (a i) (T s) ∈ Ico (0:ℝ) 1 := fun {s} hs hs' => by
    have h4 := (h.sit i).bt_mem (T s)
    exact ⟨h4.1, h4.2.trans_lt h.a1⟩
  have hP := h.prj
  have hτI : ∀ {x : ℝ}, x ∈ Icc 0 τ → x ∈ I := fun hx => ⟨hx.1, hx.2.trans hP.le⟩
  have hFτ : ∀ {x : ℝ}, τ ≤ x → pt Complex.I ∈ Past F x := fun {x} hx => ⟨τ, ⟨hP.pos.le, hx⟩, hP.at_⟩
  -- a time in the block
  have inb : ∀ {s : ℝ}, s ∈ I → T s = t i → pt (z i) ∉ Past X s → ∃ x ∈ Ico 0 τ, R x s ∧ ∃ σ ∈ Ico (a i) 1, R' (Q x) σ ∧
      Sv (Past X s) (pt (z i)) = Sv (Past (c i) σ) (pt (z i)) := by
    intro s hs hsT hn
    have hsb := ((h.flt.block i).2.2 s hs).1 hsT
    obtain ⟨x, hx, hxs⟩ := hR.right s hsb
    have hnF : pt Complex.I ∉ Past F x := fun h' => hn ((hX x s hsb hxs).1.2 h')
    have hxτ : x < τ := not_le.1 fun h' => hnF (hFτ h')
    have hx' : x ∈ Icc 0 τ := ⟨hx.1, hxτ.le⟩
    obtain ⟨σ, hσ, hσ'⟩ := hR'.left (Q x) (hP.mapsQ hx')
    have h4 := hP.sv x hx'
    have hnβ : pt Complex.I ∉ Past β (Q x) := fun h' => by
      rw [sv_empty h'] at h4
      exact (sv_ne (isClosed_past F x) I_half hnF).ne_empty h4
    have hσ1 : σ < 1 := lt_of_le_of_ne hσ.2 fun e' => hnβ ((hc _ σ hσ hσ').1.1 ⟨1, ⟨zero_le_one, e'.ge⟩, h.fin⟩)
    exact ⟨x, ⟨hx.1, hxτ⟩, hxs, σ, ⟨hσ.1, hσ1⟩, hσ', by rw [(hX x s hsb hxs).2 hnF, (hc _ σ hσ hσ').2 hnβ, h4]⟩
  have hX0 : X.run 0 = pt 0 := by
    obtain ⟨y, hy, e'⟩ := h.flt.sup (s := 0) ⟨le_rfl, zero_le_one⟩ ⟨0, ⟨le_rfl, h.flt.T01.1.ge⟩, rfl⟩
    rw [le_antisymm hy.2 hy.1] at e'
    exact e'.trans (h.sit i).rd.tour.1.1
  refine proj_times h.whole h.hz h.rad hX0 h.tr (fun s hs hn => ?_) (fun σ hσ => ?_) fun s hs hn hg => ?_
  · rcases (h.vis hs hn).lt_or_eq with h4 | h4
    · exact ⟨_, hbt hs h4, (hbf hs h4).2⟩
    · obtain ⟨x, -, -, σ, hσ, -, h5⟩ := inb hs h4 hn
      exact ⟨σ, ⟨(h.sit i).mem.1.trans hσ.1, hσ.2⟩, h5⟩
  · rcases lt_or_ge σ (a i) with h4 | h4
    · have hσ' : σ ∈ Icc 0 (a i) := ⟨hσ.1, h4.le⟩
      obtain ⟨s, hs, e'⟩ := h.flt.clock.2.2.symm.subset ((h.sit i).mt_run hσ').1
      have h5 : T s < t i := by rw [e', h.pos i]; exact (h.sit i).mt_strict hσ' h.amem h4
      obtain ⟨h6, h7⟩ := hbf hs h5
      exact ⟨s, hs, h6, by rw [h7, e', (h.sit i).bt_mt hσ']⟩
    · have hσ' : σ ∈ Icc (a i) 1 := ⟨h4, hσ.2.le⟩
      obtain ⟨ρ, hρ, hρσ⟩ := hR'.right σ hσ'
      have hnβ : pt Complex.I ∉ Past β ρ := fun h' => h.free hσ ((hc ρ σ hσ' hρσ).1.2 h')
      obtain ⟨x, hx, rfl⟩ := hP.img.symm.subset hρ
      have h5 := hP.sv x hx
      have hnF : pt Complex.I ∉ Past F x := fun h' => by
        rw [sv_empty h'] at h5
        exact (sv_ne (isClosed_past β _) I_half hnβ).ne_empty h5.symm
      obtain ⟨s, hs, hxs⟩ := hR.left x (hτI hx)
      refine ⟨s, ⟨h1.trans hs.1, hs.2.trans h3⟩, fun h' => hnF ((hX x s hs hxs).1.1 h'), ?_⟩
      rw [(hX x s hs hxs).2 hnF, (hc _ σ hσ' hρσ).2 hnβ, h5]
  · rcases (h.vis hs hn).lt_or_eq with h4 | h4
    · refine ⟨_, hbt hs h4, (hbf hs h4).2, ?_⟩
      have hnf : ¬ flatInterior T s := by
        rintro ⟨s₁, i1, s₂, i2, l1, l2, e'⟩
        have h5 : T s₂ = T s := le_antisymm (e' ▸ h.flt.clock.2.1 i1 hs l1.le) (h.flt.clock.2.1 hs i2 l2.le)
        have h6 := hbf i2 (h5 ▸ h4)
        have h7 := hbf i1 (e' ▸ h5 ▸ h4)
        exact hg s₁ i1 s₂ i2 l1 l2 h6.1 (by rw [h6.2, h7.2, e'])
      rw [h.flt.run s hs hnf]
      rcases hs.1.eq_or_lt with h0 | h0
      · rw [← h0, h.flt.T01.1]
        have h5 : bt S B v (c i) (a i) 0 = 0 := by
          have := (h.sit i).bt_mt (τ := 0) ⟨le_rfl, (h.sit i).pos.le⟩
          rwa [Sit.mt_zero] at this
        rw [h5, (h.sit i).zero]
        exact (h.sit i).rd.tour.1.1
      · refine (h.sit i).tip fun ε hε => ?_
        have hs1 : s < 1 := lt_of_le_of_ne hs.2 fun e' => by
          rw [e', h.flt.T01.2] at h4
          exact absurd h4 (not_lt.2 (by rw [h.pos i]; exact ((h.sit i).mt_run h.amem).1.2))
        obtain ⟨δ, hδ, hd⟩ := Metric.continuousOn_iff.1 h.flt.clock.1 s hs (min ε (t i - T s)) (lt_min hε (by linarith))
        have i1 : max (s - δ / 2) 0 ∈ I := ⟨le_max_right _ _, max_le (by linarith [hs.2]) zero_le_one⟩
        have i2 : min (s + δ / 2) 1 ∈ I := ⟨le_min (by linarith [hs.1]) zero_le_one, min_le_right _ _⟩
        have l1 : max (s - δ / 2) 0 < s := max_lt (by linarith) h0
        have l2 : s < min (s + δ / 2) 1 := lt_min (by linarith) hs1
        have d1 := hd _ i1 (by rw [Real.dist_eq, abs_lt]; exact ⟨by linarith [le_max_left (s - δ / 2) 0], by linarith⟩)
        have d2 := hd _ i2 (by rw [Real.dist_eq, abs_lt]; exact ⟨by linarith, by linarith [min_le_left (s + δ / 2) 1]⟩)
        rw [Real.dist_eq] at d1 d2
        have m2 := d2.trans_le (min_le_right _ _)
        have h5 : T (min (s + δ / 2) 1) < t i := by linarith [(abs_lt.1 m2).2]
        have h6 := h.flt.clock.2.1 i1 i2 (l1.trans l2).le
        refine ⟨_, _, d1.trans_le (min_le_left _ _), d2.trans_le (min_le_left _ _), h6, (h.flt.maps i2).1, fun e' => ?_⟩
        have g1 := hbf i1 (h6.trans_lt h5)
        have g2 := hbf i2 h5
        exact hg _ i1 _ i2 l1 l2 g2.1 (by rw [g1.2, g2.2, e'])
    · obtain ⟨x, hx, hxs, σ, hσ, hσ', h5⟩ := inb hs h4 hn
      have hsb := ((h.flt.block i).2.2 s hs).1 h4
      refine ⟨σ, ⟨(h.sit i).mem.1.trans hσ.1, hσ.2⟩, h5, ?_⟩
      rw [hR.run x s hxs, hR'.run _ σ hσ']
      refine congrArg f (hP.run x ⟨hx.1, hx.2.le⟩ fun x₁ j1 x₂ j2 l1 l2 e' => ?_)
      have h6 := (hP.inj x₁ j1 x₂ j2).1 e'
      have n1 : pt Complex.I ∉ Past F x₁ := hP.not_mem (l1.trans hx.2)
      have n2 : pt Complex.I ∉ Past F x₂ := fun h' => by
        rw [sv_empty h'] at h6
        exact (sv_ne (isClosed_past F x₁) I_half n1).ne_empty h6
      obtain ⟨s₁, k1, r1⟩ := hR.left x₁ (hτI j1)
      obtain ⟨s₂, k2, r2⟩ := hR.left x₂ (hτI j2)
      refine hg s₁ ⟨h1.trans k1.1, k1.2.trans h3⟩ s₂ ⟨h1.trans k2.1, k2.2.trans h3⟩ (hlt _ _ _ _ r1 hxs l1) (hlt _ _ _ _ hxs r2 l2)
        (fun h' => n2 ((hX _ _ k2 r2).1.1 h')) ?_
      rw [(hX _ _ k1 r1).2 n1, (hX _ _ k2 r2).2 n2, h6]

end One

end IGBlueprint.Lib.N51_3Fin
