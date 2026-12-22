import IGBlueprint.Lib.N30_4FinJoiG

/-!
# Node 30.4, `OneMoreJoin`: the step from one contact to the next

`step`: let the relative integers be known when the last request is cut at `b`, before its last cut `c`. The
windows off the other components give stages before a join. At the supremum `β` of their exits the ray has
reached `c` or another component. By the limit clause of 30.3 the integer of every contact is
read from the record cut at `β`. So the relative integers are known there, and fewer requests are left.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N30_4FinJoi

open IGBlueprint IGBlueprint.Lib.N22_1Fin IGBlueprint.Lib.N25_1Fin IGBlueprint.Lib.N30_2Rec
  IGBlueprint.Lib.N30_2Meas IGBlueprint.Lib.N30_3Fin IGBlueprint.Lib.N30_3FinAdv
  IGBlueprint.Lib.N30_3FinTd IGBlueprint.Lib.N30_4Fin

variable {n m : ℕ} {Ω : Type} [MeasurableSpace Ω] {d : Survey n} {P : Measure Ω}
  {r : SurveyRun d m Ω} {l : Ω → Fin n} {a b c β : Ω → RayCut} {x : Ω}

omit [MeasurableSpace Ω] in
theorem last_label (x : Ω) : ((snocRun r l b).s x (Fin.last m)).label = l x := by rw [snoc_last]

/-- **The step from one contact to the next.** -/
theorem step (h30 : Input30_3) (ho : d.ordinary) (hr : Geo P r) (hb : Kn P r l b) (hc : Kn P r l c)
    (hb0 : ∀ᵐ x ∂P, b x ≠ .seed) (hc0 : ∀ᵐ x ∂P, c x ≠ .seed) (hbc : ∀ᵐ x ∂P, tcv (b x) ≤ tcv (c x))
    (hrel : (snocRun r l b).relativeKnown P) :
    ∃ β : Ω → RayCut, Kn P r l β ∧ (∀ᵐ x ∂P, β x ≠ .seed) ∧ (∀ᵐ x ∂P, tcv (b x) ≤ tcv (β x)) ∧ (∀ᵐ x ∂P, tcv (β x) ≤ tcv (c x)) ∧
      (snocRun r l β).relativeKnown P ∧ ∀ᵐ x ∂P, β x = c x ∨ nn r l β x < nn r l b x := by
  have hn : NeZero n := ⟨fun h => (h ▸ hb.lab.2.choose []).elim0⟩
  have hs := hr.1
  have hrg := (N30_2FinG.ae_rays hs).2
  have hGb : Geo P (snocRun r l b) := hb.geo hr
  have hz : ∀ i, d.z i ∈ points d.b.U := fun i => (hs.2.2.2.2.2.2.1 i).1
  obtain ⟨W, hW, hF⟩ := exists_family d.b.U d.z hz
  have hcb : Kn P (snocRun r l b) l c := hc.next hGb.meas
  let G : ℕ → Set Ω := fun k => {x | Disjoint (shut (d.z (l x)) (W k (l x))) (Oth (snocRun r l b) x)}
  have hG : ∀ k, Rd P (snocRun r l b).Z (G k) := fun k => rd_oth hGb hrel hcb.lab (W k) fun i => (hW k i).2.2.1
  let A : ℕ → Ω → RayCut := fun q => wc (snocRun r l b) l W c (G q) q
  have hA : ∀ q, Kn P (snocRun r l b) l (A q) := fun q => Kn.window (r := snocRun r l b) hrg hW hcb hc0 (hG q) q
  have hAf : ∀ q x, A q x ≠ .full := fun q x => by
    show wc _ _ _ _ _ _ _ ≠ _
    unfold wc; split_ifs <;> simp
  have hAc : ∀ q x, Bef (A q x) (tcv (c x)) := fun q x => (wc_bef q).2 fun _ => Or.inl le_rfl
  let β : Ω → RayCut := fun x => .cut (bs (tcv (b x)) fun q => A q x)
  have hβt : ∀ᵐ x ∂P, ∀ t, bs (tcv (b x)) (fun q => A q x) ≤ t ↔ tcv (b x) ≤ t ∧ ∀ q, Bef (A q x) t :=
    hbc.mono fun x hx t => bs_le hx (fun q => hAc q x) (fun q => hAf q x) t
  have hβc : ∀ᵐ x ∂P, tcv (β x) ≤ tcv (c x) := by
    filter_upwards [hβt, hbc] with x h1 h2
    exact (h1 _).2 ⟨h2, fun q => hAc q x⟩
  have hβb : ∀ᵐ x ∂P, tcv (b x) ≤ tcv (β x) := hβt.mono fun x h1 => ((h1 _).1 le_rfl).1
  have hβA : ∀ᵐ x ∂P, ∀ q, Le (A q x) (β x) := hβt.mono fun x h1 q hq =>
    ⟨by simp [β], (((h1 _).1 le_rfl).2 q).resolve_left hq⟩
  have hcl : ∀ᵐ x ∂P, Ray.live (around d.b.U (d.z (l x))) (r.γ x (l x)) (tcv (c x)) := by
    filter_upwards [hc.valid, hc.full, hc0] with x h1 h2 h3
    rw [cut_of h2 h3] at h1; exact h1
  have hβ : Kn P r l β := by
    refine ⟨hb.lab, (Rd.const False).congr (ae_of_all _ fun x => ?_), fun t => ?_, ae_of_all _ fun x => by simp [β], ?_⟩
    · show False ↔ β x = .seed
      simp [β]
    · refine (Rd.iUnion fun q => (hb.down hs hr.meas hb0 (hA q) t).compl).compl.congr ?_
      filter_upwards [hβt, hb0] with x h1 h2
      have h3 : Bef (β x) t ↔ tcv (b x) ≤ t ∧ ∀ q, Bef (A q x) t := by
        rw [← h1 t]; simp [Bef, β, tcv]
      have h4 : Bef (b x) t ↔ tcv (b x) ≤ t := by simp [Bef, h2]
      show x ∈ (⋃ q, {x | Bef (b x) t ∧ Bef (A q x) t}ᶜ)ᶜ ↔ Bef (β x) t
      rw [h3, ← h4]
      simp only [mem_compl_iff, mem_iUnion, mem_ofPred_eq, not_exists, not_not]
      exact ⟨fun h => ⟨(h 0).1, fun q => (h q).2⟩, fun h q => ⟨h.1, h.2 q⟩⟩
    · filter_upwards [hcl, hβc] with x h1 h2
      exact live_mono h1 h2
  have hGβ : Geo P (snocRun r l β) := hβ.geo hr
  have hβb' : Kn P (snocRun r l b) l β := hβ.next hGb.meas
  have hG3 : Geo P (snocRun (snocRun r l b) l β) := hβb'.geo hGb
  -- the records
  have R1 : Recovers P (snocRun r l β).Z (snocRun r l b).Z :=
    hb.recovers hrg hβ.full (hβb.mono fun x hx _ => ⟨by simp [β], hx⟩) hGβ.meas
  have R3 : Recovers P (snocRun r l β).Z (snocRun (snocRun r l b) l β).Z := by
    obtain ⟨-, φ, hφ, hφe⟩ := R1
    refine ⟨hGβ.meas, fun M => φ M ++ [entry M m], measurable_append hφ (measurable_entry m), ?_⟩
    filter_upwards [hφe] with x h
    rw [h, entry_snocZ, Z_snoc (r := snocRun r l b)]
    rfl
  have RA : ∀ q, Recovers P (snocRun r l β).Z (snocRun (snocRun r l b) l (A q)).Z := fun q =>
    N30_4Fin.Recovers.trans R3 ((hA q).recovers hrg hβb'.full (hβA.mono fun x hx => hx q) hG3.meas)
  -- the stages before a join
  have hst := stagesExist P (snocRun r l b) (Fin.last m) A hGb
  simp only [last_label, sn_anchor'] at hst
  obtain ⟨g, hg1, hg2, hg3⟩ := hst (hb0.mono fun x hx => sn_active'.2 hx) (fun q => (hA q).geo hGb) (by
    filter_upwards [hrg, hcl, hc.full, hc0] with x h1 h2 h3 h4 q hq i hi hi'
    refine (wc_off (r := snocRun r l b) (O := Oth (snocRun r l b) x) h1 hW (cut_of h3 h4) h2 (fun h => h) hq).mono_right ?_
    exact subset_iUnion₂_of_subset i ⟨hi, hi'⟩ Subset.rfl)
  have hlim := (h30 P (snocRun r l b) hs ho hGb.2.1 hGb.2.2
    (hb0.mono fun x hx => ⟨Fin.last m, sn_active'.2 hx⟩) hrel).2 g hg1
  have RJ : Recovers P (snocRun r l β).Z (Mj g) := N30_4Fin.Recovers.trans (N30_4Fin.Recovers.trans (recovers_pi hGβ.meas RA) hg2) hlim.2
  have RM : Recovers P (snocRun r l β).Z (Mr (snocRun r l b)) := N30_4Fin.Recovers.trans R1 hrel
  have RK : Recovers P (snocRun r l β).Z (sd (snocRun (snocRun r l b) l β)) := N30_4Fin.Recovers.trans R3 (seed_rec hG3)
  -- one sample
  have key : ∀ᵐ x ∂P, (β x = c x ∨ nn r l β x < nn r l b x) ∧
      (∀ i j, (snocRun r l β).sameComponent x i j ↔ (snocRun r l b).sameComponent x i j ∨ (Ej g x i ∧ Ej g x j)) ∧
      ∀ i, idx (snocRun r l β) x i = idx (snocRun r l b) x i +
        if i = Fin.last m then sd (snocRun (snocRun r l b) l β) x (Fin.last (m + 1)) (Fin.last m).castSucc else 0 := by
    filter_upwards [ae_reg hGb.fit, hb.full, hb0, hc.full, hc0, hbc, hcl, hβc, hβb, hβA, hg3] with
      x H b1 b2 c1 c2 h1 h2 h3 h4 h5 h6
    have eb := cut_of b1 b2
    have ec := cut_of c1 c2
    have eβ : β x = .cut (tcv (β x)) := rfl
    have hv := live_mono h2 h3
    have hO := oth_closed H
    have hsup := sup_cases (H.rg (l x)) h2 h1 (fun q => hAc q x) (fun q => hAf q x) hO fun s hs hd =>
      wc_win (r := snocRun r l b) (G := G) H.rg (H.seeds _) hW hF ec h2 hO (fun k hk => hk) hs hd
    refine ⟨hsup.1.imp (fun h => ?_) fun h => nn_lt H eb eβ hv h4 h, fun i j => ?_, fun i => ?_⟩
    · rw [ec]; exact congrArg RayCut.cut h
    · have hE : ∀ i, Ht (snocRun r l b) x (Sn d.b.U (d.z (l x)) (r.γ x (l x)) (tcv (β x))) i ↔ Ej g x i := fun i => by
        refine ht_joined H eb g (A := A) (fun q hq => ?_) ?_ (fun i hi y => ?_) i
        · rw [seen_tcv (hAf q x) hq]
          exact sn_mono (H.rg (l x)) hv (h5 q hq).2
        · refine hsup.2.trans (closure_mono (union_subset_union_right _ ?_))
          exact iUnion_mono fun q => iUnion_mono fun hq => (seen_tcv (hAf q x) hq).symm.subset
        · exact h6 i hi y
      rw [grow_iff H eb eβ hv h4 i j, hE, hE]
    · refine Fin.lastCases ?_ (fun i => ?_) i
      · rw [ite_eq_left rfl]
        have a1 : (snocRun (snocRun r l b) l β).active x (Fin.last (m + 1)) := sn_active'.2 (by simp [β])
        have a2 : (snocRun (snocRun r l b) l β).active x (Fin.last m).castSucc := (sn_active _).2 (sn_active'.2 b2)
        unfold sd
        rw [ite_eq_left ⟨a1, a2, by rw [snoc_last, snoc_s, snoc_last]⟩, J_sub a1 a2, sn_idx,
          sn_idx_eq (r := snocRun r l b) (r' := snocRun r l b) rfl]
        have : idx (snocRun r l β) x (Fin.last m) = idx (snocRun (snocRun r l b) l β) x (Fin.last (m + 1)) := by
          unfold idx; rw [snoc_last, snoc_last]; rfl
        rw [this]; ring
      · rw [sn_idx, sn_idx, ite_eq_right (Fin.castSucc_lt_last i).ne, add_zero]
  refine ⟨β, hβ, ae_of_all _ fun x => by simp [β], hβb, hβc, ?_, key.mono fun x hx => hx.1⟩
  refine recovers_fac (N30_4Fin.Recovers.pair RM (N30_4Fin.Recovers.pair RJ RK)) _ (key.mono fun x hx => hx.2) fun x y hx hy hxy => ?_
  refine det g (κ := fun x => sd (snocRun (snocRun r l b) l β) x (Fin.last (m + 1)) (Fin.last m).castSucc)
    ?_ ?_ (congrArg Prod.fst hxy) (congrArg (fun q => q.2.1) hxy)
    (congrFun (congrFun (congrArg (fun q => q.2.2) hxy) _) _)
  · rintro w (rfl | rfl); exacts [hx.1, hy.1]
  · rintro w (rfl | rfl); exacts [hx.2, hy.2]

end IGBlueprint.Lib.N30_4FinJoi
