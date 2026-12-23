import IGBlueprint.Lib.N64_2FinLay
import IGBlueprint.Lib.N10_9MsFin

/-!
# Node 64.2: the past and the cell of the target

`cutStep`: the step `CutStep`. `cellEqStep`: the step `CellEqStep`.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology

namespace IGBlueprint.Lib.N64_2Fin

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N47_2Fin (first_run run_mem)
open IGBlueprint.Lib.N51_1Fin.Tre (Av av_iff Cut trace_past atPoint_sub atPoint_open mem_atPoint)
open IGBlueprint.Lib.N36_2Fin (Past)

local notation "I" => unitInterval

variable {d : TargetFrame} {C : Chamber} {D₀ : RoundCell} {u : ℂ}

theorem Setup.frm (h : Setup d C D₀ u) : Frm d C D₀ := frm_of h.he h.he0 h.band h.sur h.cell

/-- The branch in the cell, and the time of the past of the inner fusion. -/
theorem Setup.lay (h : Setup d C D₀ u) : ∃ a b θ, Lay (X d) (chord d D₀) (d.toCell D₀) a b θ ∧ lead d D₀ = (X d).part 0 a ∧
    ∃ t ∈ Ico (0:ℝ) 1, (chord d D₀).part 0 t = Fusion.past (inner d D₀ u) ∧ Fusion.past (fusedAt d.K d.w d.g u) = (X d).part 0 (θ t) := by
  obtain ⟨a, b, θ, L, h1⟩ := exists_lay h.frm h.cell h.inn.1.sub h.inn.1.start
  obtain ⟨t, ht, h2⟩ := h.inn.2.2
  refine ⟨a, b, θ, L, h1, t, ht, h2, ?_⟩
  have hq := h.frm.target (target_pt h.frm h.sur)
  have h3 : Cut (targetBranch d.K (D₀.b.innerWord d.K) (pt (d.relative D₀ u)) (d.gapField D₀)) ((chord d D₀).part 0 t) (d.relative D₀ u) := by
    have := h.inn.1.cut
    rwa [← h2] at this
  exact cut_same h.out.cut (L.lay_cut h.out.runs h.he h.out.start h.out.sub h.inn.2.1 hq.1 h.out.hu hq.2 ht h3 h.out.split)

/-- **The step `CutStep`.** -/
theorem cutStep : CutStep := fun d C D₀ u h => by
  obtain ⟨a, b, θ, L, h1, t, ht, h2, h3⟩ := h.lay
  have htI : t ∈ I := ⟨ht.1, ht.2.le⟩
  have h4 := L.mem htI
  exact ⟨by rw [h3, h1, ← h2, L.part t htI], h3 ▸ ⟨θ t, ⟨L.ha.trans h4.1, h4.2.trans L.hb⟩, rfl⟩⟩

/-- The branch and the closed cell. -/
theorem Frm.times (h : Frm d C D₀) : ∃ a b : ℝ, 0 ≤ a ∧ a < b ∧ b ≤ 1 ∧ lead d D₀ = (X d).part 0 a ∧ (X d).run a = d.toCell D₀ (pt 0) ∧
    (∀ r ∈ Icc 0 a, (X d).run r ∈ d.toCell D₀ '' closure half → (X d).run r = d.toCell D₀ (pt 0)) ∧
    (∀ r ∈ Ico 0 b, (X d).run r ≠ d.toCell D₀ pole) ∧ (X d).run b = d.toCell D₀ pole ∧ d.toCell D₀ '' frontier half ⊆ (X d).trace := by
  obtain ⟨σ, hσ⟩ := h.x_eq
  have hS := h.cell_strip
  obtain ⟨c1, c2, c3, c4, c5⟩ := h.tiled
  have m1 : C.first d.Y ∈ I := N4_1.firstTime_mem d.Y {C.enter}
  have m2 : C.last d.Y ∈ I := N4_1.firstTime_mem d.Y {C.leave}
  have ha := hσ.mem m1
  have hb := hσ.mem m2
  have hF : ∀ x ∈ closure half, ∃ y ∈ closure C.U, d.toParent y = d.toCell D₀ x := fun x hx => by
    have h1 : StripChart (D₀.f ∘ exchange) C.U C.enter C.leave := N15_7Fin.chart_exchange h.strip
    exact ⟨(D₀.f ∘ exchange) x, (N38_1Fin.frontier_strip h1).2.1 ▸ mem_image_of_mem _ hx, rfl⟩
  refine ⟨σ (C.first d.Y), σ (C.last d.Y), ha.1, hσ.mono m1 m2 c3, hb.2, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · show (X d).part 0 ((X d).firstTime {d.toCell D₀ (pt 0)}) = _
    rw [h.cell_zero, hσ.first c1]; rfl
  · rw [hσ.run _ m1, show d.Y.run (C.first d.Y) = C.enter from first_run c1, h.cell_zero]
  · rintro r hr ⟨x, hx, hxr⟩
    obtain ⟨r', hr', rfl⟩ := hσ.surj ⟨hr.1, hr.2.trans ha.2⟩
    obtain ⟨y, hy, e⟩ := hF x hx
    rw [hσ.run r' hr'] at hxr ⊢
    have h1 := par_inj h.he h.h0 (h.cl_sub hy) (h.y_sub (run_mem _ hr')) (e.trans hxr)
    rw [h.enter_only hr' ((hσ.mono.le_iff_le hr' m1).1 hr.2) (h1 ▸ hy), h.cell_zero]
  · intro r hr hx
    obtain ⟨r', hr', rfl⟩ := hσ.surj ⟨hr.1, hr.2.le.trans hb.2⟩
    rw [hσ.run r' hr', h.cell_pole] at hx
    have h1 := par_inj h.he h.h0 (h.y_sub (run_mem _ hr')) (h.y_sub c2) hx
    exact absurd (N4_1.firstTime_le hr' h1) (not_le.2 ((hσ.mono.lt_iff_lt hr' m2).1 hr.2))
  · rw [hσ.run _ m2, show d.Y.run (C.last d.Y) = C.leave from first_run c2, h.cell_pole]
  · rintro _ ⟨x, hx, rfl⟩
    have h1 : StripChart (D₀.f ∘ exchange) C.U C.enter C.leave := N15_7Fin.chart_exchange h.strip
    have h2 : (D₀.f ∘ exchange) x ∈ frontier C.U := by rw [(N38_1Fin.frontier_strip h1).1]; exact mem_image_of_mem _ hx
    rw [hσ.trace]
    exact ⟨_, N47_2Fin.between_sub ⟨c1, c2, c3.le⟩ (c5 h2), rfl⟩

/-- **The step `CellEqStep`.** -/
theorem cellEqStep : CellEqStep := by
  intro d C D₀ u hK he h0 hB hC hc hA hs he1 hpre
  have h := frm_of he h0 hB hC hc
  obtain ⟨a, b, ha, hab, hb, hl, ra, hfst, hlst, rb, hfr⟩ := h.times
  obtain ⟨hq, hqu⟩ := h.target (target_pt h hC)
  have hS := h.cell_strip
  set F := d.toCell D₀ with hF
  set q := d.relative D₀ u with hq'
  set A := Fusion.past (fusedAt d.K d.w d.g u) with hAdef
  set E := Fusion.past (inner d D₀ u) with hE
  have hcut := hA.cut
  have hR : N51_1Fin.Tre.Runs (X d) d.e := hA.runs
  have hXs : (X d).trace ⊆ closure half := hA.sub
  have hcont : ContinuousOn F (closure half) := hS.1.1.2
  have hinj : InjOn F (closure half) := hS.2
  have hhalf : MapsTo F half half := fun x hx => by
    obtain ⟨y, hy, e⟩ := hS.1.1.1.2.2.1.mapsTo hx
    rw [← e, ← par_open he h0]; exact mem_image_of_mem _ (h.sub_disc hy)
  have hopn : IsOpen (F '' half) := by rw [hS.1.1.1.2.2.1.image_eq]; exact hS.1.1.1.2.1.1
  have hbr := N36_2Fin.isOpen_half.frontier_eq
  have h0H : pt 0 ∉ half := by
    have h1 : pt 0 ∈ frontier half := by simpa using N17_2Far.pt_real_mem 0
    rw [hbr] at h1; exact h1.2
  obtain ⟨hs, hs0⟩ := hs
  have hE0 : pt 0 ∈ E.trace := ⟨0, ⟨le_rfl, zero_le_one⟩, hs0⟩
  have haI : a ∈ I := ⟨ha, hab.le.trans hb⟩
  have hEs : (E.map F).start = F (pt 0) := by
    obtain ⟨ρ, hρ⟩ := N47_2Fin.exists_seen (hcont.mono hs) (hinj.mono hs)
    rw [hρ.start, hs0]
  have hjoin : (lead d D₀).finish = (E.map F).start := by rw [hEs, hl, N31_6.finish_part, ra]
  have hEt : (E.map F).trace = F '' E.trace := by
    obtain ⟨ρ, hρ⟩ := N47_2Fin.exists_seen (hcont.mono hs) (hinj.mono hs)
    exact hρ.trace
  have hAt : A.trace = Past (X d) a ∪ F '' E.trace := by
    rw [he1, N7_3Fin.trace_join hjoin, hl, trace_past _ haI, hEt]
  have hle : (lead d D₀).Prefix A := by rw [he1]; exact N10_9Fin.prefix_join hjoin
  have hzero : ∀ x ∈ closure half, F x ∈ Past (X d) a → x = pt 0 := fun x hx => by
    rintro ⟨r, hr, e⟩
    exact hinj hx N17_2Chart.pt_zero_mem (e.symm.trans (hfst r hr ⟨x, hx, e.symm⟩))
  have hiff : ∀ x ∈ closure half, F x ∈ A.trace ↔ x ∈ E.trace := fun x hx => by
    rw [hAt]
    constructor
    · rintro (h1 | ⟨y, hy, e⟩)
      · rw [hzero x hx h1]; exact hE0
      · exact hinj (hs hy) hx e ▸ hy
    · exact fun h1 => Or.inr ⟨x, h1, rfl⟩
  -- no boundary point is available at the past
  have hno : ¬ Av d.e (pt u) A := fun h1 => by
    obtain ⟨h2, h3⟩ := (av_iff hA.hu hcut.off).1 h1
    exact hcut.no ⟨d.e, ⟨he, h2⟩, h3⟩
  obtain ⟨r, hr, hrA⟩ := hpre
  have hAr : A.trace = Past (X d) r := by rw [← hrA, trace_past _ hr]
  have hqH : pt q ∈ half := ⟨q, hq, rfl⟩
  have hqE : pt q ∉ E.trace := fun h1 => hcut.off (hqu ▸ (hiff _ (subset_closure hqH)).2 h1)
  have hVs : E.atPoint q ⊆ half \ E.trace := atPoint_sub
  have hWs : A.atPoint u ⊆ half \ A.trace := atPoint_sub
  have hVH : E.atPoint q ⊆ closure half := fun x hx => subset_closure (hVs hx).1
  have hFV : F '' E.atPoint q ⊆ half \ A.trace := by
    rintro _ ⟨x, hx, rfl⟩
    exact ⟨hhalf (hVs hx).1, fun h1 => (hVs hx).2 ((hiff x (hVH hx)).1 h1)⟩
  have hum : pt u ∈ F '' E.atPoint q := ⟨_, mem_atPoint hq hqE, hqu⟩
  have hoff : ∀ x ∈ frontier half, F x ∉ A.atPoint u := fun x hx hxW => by
    obtain ⟨r', hr', e⟩ := hfr ⟨x, hx, rfl⟩
    have h1 := (hWs hxW).2
    have h2 : r < r' := by
      by_contra hn
      exact h1 (hAr ▸ ⟨r', ⟨hr'.1, not_lt.1 hn⟩, e⟩)
    refine hno (hrA ▸ av_later (r := r') hR ⟨hr.1, h2.trans_le hr'.2⟩ ⟨h2.le, hr'.2⟩ hXs ?_ (W := A.atPoint u) (hAr ▸ hWs)
      isPreconnected_connectedComponentIn hcut.mem (subset_closure ?_))
    · rw [e, ← hAr]; exact h1
    · rw [e]; exact hxW
  have hO : IsOpen (F '' E.atPoint q) := by
    have h1 : F '' E.atPoint q = F '' half \ F '' (closure half \ E.atPoint q) := by
      ext y
      constructor
      · rintro ⟨x, hx, rfl⟩
        refine ⟨⟨x, (hVs hx).1, rfl⟩, ?_⟩
        rintro ⟨x', hx', h2⟩
        exact hx'.2 (hinj hx'.1 (hVH hx) h2 ▸ hx)
      · rintro ⟨⟨x, hx, rfl⟩, h2⟩
        by_contra h3
        exact h2 ⟨x, ⟨subset_closure hx, fun h4 => h3 ⟨x, h4, rfl⟩⟩, rfl⟩
    rw [h1]
    exact hopn.sdiff ((isClosed_closure.sdiff atPoint_open).isCompact.image_of_continuousOn (hcont.mono sdiff_subset)).isClosed
  have hcl : closure (E.atPoint q) ⊆ closure half := closure_minimal hVH isClosed_closure
  have hsub : A.atPoint u ⊆ F '' E.atPoint q := by
    have h3 := (isPreconnected_connectedComponentIn (x := pt u) (F := half \ A.trace)).subset_or_subset hO
      isClosed_closure.isOpen_compl (disjoint_compl_right.mono_left subset_closure) (fun y hy => by
        by_cases h4 : y ∈ F '' E.atPoint q
        · exact Or.inl h4
        · refine Or.inr fun h5 => h4 ?_
          obtain ⟨x, hx, rfl⟩ := closure_minimal (image_mono subset_closure)
            (isClosed_closure.isCompact.image_of_continuousOn (hcont.mono hcl)).isClosed h5
          have h6 : x ∈ half := by
            by_contra hn
            exact hoff x (by rw [hbr]; exact ⟨hcl hx, hn⟩) hy
          have h7 : x ∉ E.trace := fun h => (hWs hy).2 ((hiff x (hcl hx)).2 h)
          obtain ⟨y, hy1, hy2⟩ := mem_closure_iff.1 hx _ (N49_3Fin.isOpen_off E).connectedComponentIn (mem_connectedComponentIn ⟨h6, h7⟩)
          refine ⟨x, ?_, rfl⟩
          rw [show E.atPoint q = _ from (connectedComponentIn_eq hy2).trans (connectedComponentIn_eq hy1).symm]
          exact mem_connectedComponentIn ⟨h6, h7⟩)
    rcases h3 with h3 | h3
    · exact h3
    · exact absurd (subset_closure hum) (h3 hcut.mem)
  refine ⟨Subset.antisymm hsub ?_, hle, fun e => ?_⟩
  · exact (isPreconnected_connectedComponentIn.image _ (hcont.mono hVH)).subset_connectedComponentIn hum hFV
  · -- the entrance is not a cut
    refine hno (e ▸ hl ▸ av_later (r := b) hR ⟨ha, hab.trans_le hb⟩ ⟨hab.le, hb⟩ hXs ?_ (W := F '' half) ?_
      (N1_2.isRegion_half.2.isPreconnected.image _ (hcont.mono subset_closure)) ⟨_, hqH, hqu⟩ ?_)
    · rw [rb]; rintro ⟨r, hr, h1⟩
      exact hlst r ⟨hr.1, hr.2.trans_lt hab⟩ h1
    · rintro _ ⟨x, hx, rfl⟩
      exact ⟨hhalf hx, fun h1 => h0H (hzero x (subset_closure hx) h1 ▸ hx)⟩
    · rw [rb]; exact hcont.image_closure ⟨pole, N17_2Chart.pole_mem, rfl⟩

end IGBlueprint.Lib.N64_2Fin
