"""Upstream comparison and verification of axiom reports for the main results."""
import argparse
import hashlib
from pathlib import Path
import re
import subprocess as sp

root = Path(__file__).resolve().parents[1]
formal = root / "formal"
rev = "7f9b65c76dcfa68df420cf2418345bcdad40c19d"
upstream = {
    "FormalConjecturesForMathlib/Combinatorics/Hypergraph/Finite.lean":
    "0823fba654c8fd849c821338e6624aefac6935a92836523dde9eb6524874949a",
    "FormalConjectures/ErdosProblems/719.lean":
    "7aa1bb617ff3de9f3a68e6f2e91e5055acd2eecced677628f341a342130f18d5",
}
reports = {
    "Sauer.Exchanges.Bent.away",
    "Sauer.Exchanges.Bent.clash",
    "Sauer.Exchanges.Bent.cross",
    "Sauer.Exchanges.Bent.first",
    "Sauer.Exchanges.Bent.interchange",
    "Sauer.Exchanges.Bent.miss",
    "Sauer.Exchanges.Bent.second",
    "Sauer.Exchanges.Owner.common_tip",
    "Sauer.Exchanges.Owner.fresh",
    "Sauer.Exchanges.Owner.hole_inj",
    "Sauer.Exchanges.Owner.mem",
    "Sauer.Exchanges.Owner.new_inj",
    "Sauer.Exchanges.Owner.not_hole",
    "Sauer.Exchanges.Triples.Can.avoid",
    "Sauer.Exchanges.Triples.Can.join",
    "Sauer.Exchanges.Triples.Enough.assign",
    "Sauer.Exchanges.Triples.Enough.orient",
    "Sauer.Exchanges.Triples.Help.cut",
    "Sauer.Exchanges.Triples.Help.gain",
    "Sauer.Exchanges.Triples.Joined.crossing",
    "Sauer.Exchanges.Triples.Labelled.central",
    "Sauer.Exchanges.Triples.Labelled.connected",
    "Sauer.Exchanges.Triples.Labelled.excess",
    "Sauer.Exchanges.Triples.Labelled.frame",
    "Sauer.Exchanges.Triples.Labelled.orient",
    "Sauer.Exchanges.Triples.Labelled.pair",
    "Sauer.Exchanges.Triples.Labelled.rest",
    "Sauer.Exchanges.Triples.Labelled.room",
    "Sauer.Exchanges.Triples.Leaf.both",
    "Sauer.Exchanges.Triples.Leaf.low",
    "Sauer.Exchanges.Triples.Leaf.mark",
    "Sauer.Exchanges.Triples.Leaf.own",
    "Sauer.Exchanges.Triples.Lenient.enlarge",
    "Sauer.Exchanges.Triples.Link.agree",
    "Sauer.Exchanges.Triples.Link.cut",
    "Sauer.Exchanges.Triples.Link.distinct",
    "Sauer.Exchanges.Triples.Link.local_of_retained",
    "Sauer.Exchanges.Triples.Link.relay",
    "Sauer.Exchanges.Triples.Local.enlarge",
    "Sauer.Exchanges.Triples.Local.widen",
    "Sauer.Exchanges.Triples.Long.pay",
    "Sauer.Exchanges.Triples.Many.of_marks",
    "Sauer.Exchanges.Triples.Offender.symm",
    "Sauer.Exchanges.Triples.Policy.discount",
    "Sauer.Exchanges.Triples.Policy.estimate",
    "Sauer.Exchanges.Triples.Policy.no_donors",
    "Sauer.Exchanges.Triples.Policy.price",
    "Sauer.Exchanges.Triples.Policy.price_save",
    "Sauer.Exchanges.Triples.Policy.saved",
    "Sauer.Exchanges.Triples.Policy.supplied",
    "Sauer.Exchanges.Triples.Ready.one",
    "Sauer.Exchanges.Triples.Rows.fixed",
    "Sauer.Exchanges.Triples.Rows.fork",
    "Sauer.Exchanges.Triples.Rows.fourth",
    "Sauer.Exchanges.Triples.Rows.free",
    "Sauer.Exchanges.Triples.Rows.sub",
    "Sauer.Exchanges.Triples.Rows.switch",
    "Sauer.Exchanges.Triples.Square.close",
    "Sauer.Exchanges.Triples.Top.available",
    "Sauer.Exchanges.Triples.Top.get",
    "Sauer.Exchanges.Triples.all_paid",
    "Sauer.Exchanges.Triples.all_selected",
    "Sauer.Exchanges.Triples.alternative",
    "Sauer.Exchanges.Triples.apart",
    "Sauer.Exchanges.Triples.at_rate",
    "Sauer.Exchanges.Triples.back",
    "Sauer.Exchanges.Triples.blocked",
    "Sauer.Exchanges.Triples.charged",
    "Sauer.Exchanges.Triples.choose_single",
    "Sauer.Exchanges.Triples.code_diff",
    "Sauer.Exchanges.Triples.code_one",
    "Sauer.Exchanges.Triples.compensated",
    "Sauer.Exchanges.Triples.cover_exception",
    "Sauer.Exchanges.Triples.crossing",
    "Sauer.Exchanges.Triples.danger",
    "Sauer.Exchanges.Triples.delta",
    "Sauer.Exchanges.Triples.different",
    "Sauer.Exchanges.Triples.discounted",
    "Sauer.Exchanges.Triples.erdos_719_replacements",
    "Sauer.Exchanges.Triples.erdos_719_single",
    "Sauer.Exchanges.Triples.exchange",
    "Sauer.Exchanges.Triples.flip",
    "Sauer.Exchanges.Triples.flipA",
    "Sauer.Exchanges.Triples.flipB",
    "Sauer.Exchanges.Triples.full",
    "Sauer.Exchanges.Triples.fully_selected_four",
    "Sauer.Exchanges.Triples.geometric",
    "Sauer.Exchanges.Triples.geometric4",
    "Sauer.Exchanges.Triples.hard_even",
    "Sauer.Exchanges.Triples.keep_size",
    "Sauer.Exchanges.Triples.last",
    "Sauer.Exchanges.Triples.leaves",
    "Sauer.Exchanges.Triples.length3",
    "Sauer.Exchanges.Triples.link_exists",
    "Sauer.Exchanges.Triples.live_card",
    "Sauer.Exchanges.Triples.long_book",
    "Sauer.Exchanges.Triples.lost",
    "Sauer.Exchanges.Triples.mem_live",
    "Sauer.Exchanges.Triples.mem_poor",
    "Sauer.Exchanges.Triples.mem_spare",
    "Sauer.Exchanges.Triples.minimal",
    "Sauer.Exchanges.Triples.mixed",
    "Sauer.Exchanges.Triples.mixed4",
    "Sauer.Exchanges.Triples.multi",
    "Sauer.Exchanges.Triples.no_bonus",
    "Sauer.Exchanges.Triples.no_poor",
    "Sauer.Exchanges.Triples.no_return",
    "Sauer.Exchanges.Triples.one_mark",
    "Sauer.Exchanges.Triples.one_short",
    "Sauer.Exchanges.Triples.original",
    "Sauer.Exchanges.Triples.other_tip",
    "Sauer.Exchanges.Triples.outside",
    "Sauer.Exchanges.Triples.pair_clear",
    "Sauer.Exchanges.Triples.paired_even",
    "Sauer.Exchanges.Triples.payer_count",
    "Sauer.Exchanges.Triples.pick",
    "Sauer.Exchanges.Triples.policy_exists",
    "Sauer.Exchanges.Triples.prepend",
    "Sauer.Exchanges.Triples.renamed",
    "Sauer.Exchanges.Triples.restore",
    "Sauer.Exchanges.Triples.save_pair",
    "Sauer.Exchanges.Triples.simultaneous",
    "Sauer.Exchanges.Triples.simultaneous4",
    "Sauer.Exchanges.Triples.single_four",
    "Sauer.Exchanges.Triples.single_replacements",
    "Sauer.Exchanges.Triples.slice",
    "Sauer.Exchanges.Triples.swaps.forced",
    "Sauer.Exchanges.Triples.swaps.four",
    "Sauer.Exchanges.Triples.swaps.ne",
    "Sauer.Exchanges.Triples.swaps.symm",
    "Sauer.Exchanges.Triples.swaps.third",
    "Sauer.Exchanges.Triples.swaps.unique",
    "Sauer.Exchanges.Triples.table",
    "Sauer.Exchanges.Triples.tally",
    "Sauer.Exchanges.Triples.three_marks",
    "Sauer.Exchanges.Triples.through",
    "Sauer.Exchanges.Triples.top_cover",
    "Sauer.Exchanges.Triples.top_exists",
    "Sauer.Exchanges.Triples.two_family",
    "Sauer.Exchanges.Triples.two_marks",
    "Sauer.Exchanges.Triples.two_replacements",
    "Sauer.Exchanges.Triples.union_mono",
    "Sauer.Exchanges.Triples.union_sdiff",
    "Sauer.Exchanges.Triples.unlike",
    "Sauer.Exchanges.Triples.use_discount",
    "Sauer.Exchanges.choose_directions",
    "Sauer.Exchanges.distinct_pairs",
    "Sauer.Exchanges.exposed",
    "Sauer.Exchanges.inside_classes",
    "Sauer.Exchanges.kept_face",
    "Sauer.Exchanges.one_short",
    "Sauer.Exchanges.owner_coords",
    "Sauer.Exchanges.pay_row",
    "Sauer.Exchanges.pending_count",
    "Sauer.Exchanges.preassign",
    "Sauer.Exchanges.replace_contacts",
    "Sauer.MaximalSize.hit",
    "Sauer.Packed.add",
    "Sauer.Pays.mono",
    "Sauer.Private.clear",
    "Sauer.Private.eq",
    "Sauer.Private.meet",
    "Sauer.Private.share",
    "Sauer.Private.unique",
    "Sauer.Small.mem_pending",
    "Sauer.Small.pair_cover",
    "Sauer.Touch.common",
    "Sauer.Touch.keep",
    "Sauer.Touch.side",
    "Sauer.Touch.symm",
    "Sauer.Touch.unique",
    "Sauer.after_cover",
    "Sauer.erdos_719_of_cover",
    "Sauer.in_contact",
    "Sauer.long_contact",
    "Sauer.mark_sub",
    "Sauer.marked",
    "Sauer.mem_overlap",
    "Sauer.pack_exists",
    "Sauer.partition_of_packing",
    "Sauer.self_touch",
    "Sauer.simplex",
    "Sauer.touching_face",
    "Sauer.vanish",
}


def require(cond, msg):
    if not cond:
        raise ValueError(msg)


def extract(text, pat):
    m = re.search(pat, text, re.S)
    require(m, "Pattern missing: " + pat)
    return m[1]


def compare(directory):
    data = {}
    for path, digest in upstream.items():
        name = path.split("/")[-1]
        if directory is not None:
            raw = (directory/name).read_bytes()
        else:
            url = f"https://raw.githubusercontent.com/google-deepmind/formal-conjectures/{rev}/{path}"
            raw = sp.check_output(["curl", "-fsSL", "--retry", "4", "--max-time", "75", url])
        require(hashlib.sha256(raw).hexdigest() == digest, f"Unexpected upstream {name}")
        data[name] = raw.decode()
    local = (formal/"Statement.lean").read_text()
    for name in ("IsUniform", "ContainsCompleteHypergraph", "IsCompleteHypergraphDecomposition",
                 "extremalNumber", "cliqueExtremalNumber"):
        pattern = r"(?m)^((?:noncomputable )?def " + name + r" .*?)\n\n"
        require(extract(local, pattern) == extract(data["Finite.lean"], pattern), name)
    def statement(text, name):
        return " ".join(extract(text, r"theorem "+name+r" :(.*?) := by").split())
    stmt = statement(data["719.lean"], "erdos_719")
    prefix = "∀ r : ℕ, 2 ≤ r → ∀ (n : ℕ) (H : Finset (Finset (Fin n))),"
    require(stmt.startswith(prefix), "Unexpected upstream quantifiers")
    body = stmt[len(prefix):]

    source = (formal / "OneBridge.lean").read_text()
    condition = " (∃ M, MaximalSize (simplices H r) M ∧ SingleTest M (simplices H r)) →"
    require(statement(source, "erdos_719_single") ==
            prefix + condition + body, "Replacement condition or restricted conclusion changed")
    print(f"Five definitions and the restricted #719 conclusion match Formal Conjectures at {rev}.")
    print("Inserted hypothesis only:", condition.strip())

def audit(log):
    actual = set()
    for line in log.read_text().splitlines():
        m = re.fullmatch(r"'([^']+)' (depends on axioms: \[(.*?)\]|does not depend on any axioms)", line)
        if not m:
            require(not line.strip(), "Unparsed axiom report: " + line)
            continue
        actual.add(m[1])
        used = set(m[3].split(", ")) if m[3] else set()
        require(used <= {"propext", "Classical.choice", "Quot.sound"}, line)
    require(actual == reports, f"Unexpected or missing reports {actual ^ reports}")
    print(f"{len(actual)} reports checked. Only standard axioms.")


if __name__ == "__main__":
    parser = argparse.ArgumentParser()
    parser.add_argument("--upstream", action="store_true")
    parser.add_argument("--source-dir", type=Path)
    parser.add_argument("--axioms", type=Path)
    args = parser.parse_args()
    if args.upstream or args.source_dir:
        compare(args.source_dir)
    if args.axioms:
        audit(args.axioms)
    if not any((args.upstream, args.source_dir, args.axioms)):
        parser.error("Choose --upstream, --source-dir or --axioms.")
