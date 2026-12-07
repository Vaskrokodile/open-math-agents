import OMAStatements.S_mo_187699
import Mathlib

/-!
# OMA Solution for mo-187699 (Mega-Armada V6+ Shard 2)
- discovered_by_model: flagship_math_150m
- raw_decoded_dsl: <ACT><TOOL=MOD_OBSTRUCT>prime=1;b_in={0,1}</ACT><EOS>
- verified_math_object: {"divisors": [1, "p"], "b_vals": [0, 1]}
-/

open OMA.S_mo_187699

theorem OMA.solution : type_of% @OMA.S_mo_187699.main := by
  intro p hp
  refine ⟨fun d hd => hp.eq_one_or_self_of_dvd d hd, fun a b => ?_⟩
  constructor
  · intro h
    rcases b with _ | _ | b
    · left; omega
    · right; omega
    · exfalso
      have hp_pos : 0 < p := hp.pos
      nlinarith
  · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) <;> ring
