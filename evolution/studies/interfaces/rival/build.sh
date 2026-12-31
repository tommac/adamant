#!/bin/sh
# Builds the program and its tests: ./build.sh [OUT]. rules.bfc has to pass the strict gate; everything else is assembled and its tests are run.
set -eu
here=$(cd "$(dirname "$0")" && pwd)
root=$(cd "$here/../../../.." && pwd)
tools=${RIVAL_TOOLS:-$root/target/b220/target}
out=${1:-$root/target/study/rival}
export BAIFAI_MAX_MEMORY=4096 BAIFAI_COMPILER="$tools/baifai/rebuilt.bf"
mkdir -p "$out/build"
cp "$here"/*.bfc "$here"/*.bfp "$out/build/"
cd "$out/build"
b="$tools/release/baifai"
step() { "$b" --json "$@" > reply.json || { cat reply.json; exit 1; }; }
step build-total rules.bfc rules.bf
for m in sha.bfc text.bfp world.bfp judge.bfp rival.bfp; do
  step assemble "$m" "${m%.*}.bf"
  step run "${m%.*}.bf" --max-steps 100000000 --max-depth 5000
done
"$tools/dripstone/native" --allow fs.read,fs.write,clock,net,proc rival.bf "$tools/dripstone/native_rt.bf" rival.new
"$tools/dripstone/native" --fault --allow fs.read,fs.write,clock,net,proc rival.bf "$tools/dripstone/native_rt.bf" fault.new
chmod +x rival.new fault.new
mv rival.new "$out/rival"
mv fault.new "$out/rival-fault"
echo "$out/rival"
